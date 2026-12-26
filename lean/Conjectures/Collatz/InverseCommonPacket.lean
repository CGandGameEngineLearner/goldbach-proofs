import Mathlib
open Finset
namespace PK

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
def tn (n x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n
def cnt (n x : ℕ) := ((range n).filter (fun j => tn j x % 2 = 1)).card
def c (j : ℕ) := 6*(j/2)+4+2*(j % 2)
def cost {s m : ℕ} (u : Fin s → Fin (m+1)) := ∑ j : Fin s, c (u j).val
def f (D r w : ℕ) := w/D*r + ((w % D+r)-D)
def pool (m s z : ℕ) := (Icc 1 (2^m*z)).filter fun x => tn m x = z ∧ cnt m x = s
def units (k : ℕ) := (range (3^(k+1))).filter fun z => z % 3 ≠ 0


private theorem dyn_cnt_zero (x : ℕ) : cnt 0 x = 0 := by simp [cnt]

private theorem dyn_tn_succ (n x : ℕ) : tn (n+1) x = T (tn n x) := rfl

private theorem dyn_cnt_succ (n x : ℕ) :
    cnt (n+1) x = cnt n x + (if tn n x % 2 = 1 then 1 else 0) := by
  simp only [cnt,Finset.card_filter,sum_range_succ]

theorem tn_add (a b x : ℕ) : tn (a+b) x = tn b (tn a x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc,dyn_tn_succ,ih,dyn_tn_succ b]

theorem cnt_add (a b x : ℕ) : cnt (a+b) x = cnt a x + cnt b (tn a x) := by
  induction b with
  | zero => simp [cnt]
  | succ b ih =>
    rw [← Nat.add_assoc,dyn_cnt_succ,ih,tn_add,dyn_cnt_succ b,Nat.add_assoc]

theorem translate (h b u : ℕ) :
    tn h (b+2^h*u) = tn h b + 3^(cnt h b)*u ∧ cnt h (b+2^h*u) = cnt h b := by
  induction h generalizing u with
  | zero => simp [dyn_cnt_zero,tn]
  | succ h ih =>
    obtain ⟨ht,hc⟩ := ih (2*u)
    rw [pow_succ 2, mul_assoc (2^h), dyn_tn_succ, dyn_tn_succ h b,
      dyn_cnt_succ h b,dyn_cnt_succ,ht,hc,
      show 3^(cnt h b)*(2*u) = 2*(3^(cnt h b)*u) by ring]
    have he : (tn h b + 2*(3^(cnt h b)*u)) % 2 = tn h b % 2 := by omega
    rw [he]
    refine ⟨?_,rfl⟩
    by_cases hz : tn h b % 2 = 1
    · rw [ite_eq_left hz,pow_succ,show 3^(cnt h b)*3*u = 3*(3^(cnt h b)*u) by ring]
      unfold T
      split_ifs <;> omega
    · rw [ite_eq_right hz,add_zero]
      unfold T
      split_ifs <;> omega

theorem dyn_bound (m x : ℕ) :
    3^(cnt m x)*x ≤ 2^m*tn m x ∧
    2^m*tn m x < 3^(cnt m x)*x + 2^m*3^(cnt m x) := by
  induction m with
  | zero => simp [dyn_cnt_zero,tn]
  | succ m ih =>
    rw [dyn_tn_succ,dyn_cnt_succ,pow_succ 2,mul_assoc (2^m) 2 (T _)]
    by_cases h : tn m x % 2 = 1
    · have he : 2 * T (tn m x) = 3 * tn m x + 1 := by
        unfold T
        split <;> omega
      rw [ite_eq_left h,pow_succ,he]
      have hp : 2^m ≤ 2^m * 3^(cnt m x) := Nat.le_mul_of_pos_right _ (by positivity)
      constructor <;> nlinarith only [ih.1, ih.2, hp, show 0 < 2^m by positivity]
    · have he : 2 * T (tn m x) = tn m x := by
        unfold T
        split <;> omega
      rw [ite_eq_right h,add_zero,he]
      exact ⟨ih.1,by nlinarith only [ih.2, show 0 < 2^m * 3^(cnt m x) by positivity]⟩

private theorem dyn_zero (e : ℕ) : tn e 0 = 0 ∧ cnt e 0 = 0 := by
  induction e with
  | zero => simp [dyn_cnt_zero,tn]
  | succ e ih => simp [dyn_tn_succ,dyn_cnt_succ,ih.1,ih.2,T]

theorem even_steps (e x : ℕ) : tn e (2^e*x) = x ∧ cnt e (2^e*x) = 0 := by
  simpa only [zero_add,(dyn_zero e).1,(dyn_zero e).2,pow_zero,one_mul] using translate e 0 x

theorem odd_step (x : ℕ) (hx : x % 2 = 1) :
    tn 1 x = (3*x+1)/2 ∧ cnt 1 x = 1 := by
  have he : tn 0 x = x := rfl
  have h0 : cnt 0 x = 0 := by simp [cnt]
  rw [dyn_tn_succ,dyn_cnt_succ,he,h0]
  simp [T,hx]

def bag (m k z h b D : ℕ) (R : Finset ℕ) :=
  (pool m k z).filter fun x => x % (2^h) = b ∧ x % D ∈ R

private theorem dyn_strict (m x q : ℕ) (hx : x < 2^m*q) :
    tn m x < 3^(cnt m x)*q := by
  induction m generalizing q with
  | zero => simpa [dyn_cnt_zero,tn] using hx
  | succ m ih =>
    rw [pow_succ, mul_assoc] at hx
    have hu := ih (2*q) hx
    rw [show 3^(cnt m x)*(2*q) = 2*(3^(cnt m x)*q) by ring] at hu
    rw [dyn_tn_succ,dyn_cnt_succ]
    by_cases h : tn m x % 2 = 1
    · rw [ite_eq_left h,pow_succ,
        show 3^(cnt m x)*3*q = 3*(3^(cnt m x)*q) by ring]
      unfold T
      split <;> omega
    · rw [ite_eq_right h,add_zero]
      unfold T
      split <;> omega

theorem win (n m k y : ℕ) (hm : m ≤ n) (hk : 0 < k) (hy : 3^k < y)
    (hu : y < 2*3^k) : ∃ a : ℕ, ∀ h b D : ℕ, ∀ R : Finset ℕ,
    bag m k (2^(n-m)*y) h b D R ⊆
      (Ico (2^n) (2^(n+1))).filter (fun x =>
        a ≤ x ∧ x < a + 2^m ∧ x % (2^h) = b ∧ x % D ∈ R ∧
        tn m x = 2^(n-m)*y ∧ tn n x = y) := by
  have hp : 0 < 3^k := lt_trans (show 0 < 1 by decide) (one_lt_pow₀ (by decide : (1:ℕ) < 3) hk.ne')
  have he : 2^m * 2^(n-m) = 2^n := by rw [← pow_add,Nat.add_sub_of_le hm]
  refine ⟨(2^n*y)/(3^k)+1-2^m,?_⟩
  intro h b D R x hx
  obtain ⟨hx,hb,hR⟩ := mem_filter.mp hx
  obtain ⟨_,ht,hc⟩ := mem_filter.mp hx
  have hh := dyn_bound m x
  rw [hc,ht,← mul_assoc,he] at hh
  have hlo : 2^n ≤ x := by
    by_contra! hlt
    have hs := dyn_strict m x (2^(n-m)) (by rwa [he])
    rw [ht,hc,mul_comm (3^k)] at hs
    exact (not_lt_of_ge (Nat.mul_le_mul_left _ hy.le)) hs
  have hhi : x < 2^(n+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 3^k)
    calc
      3^k*x ≤ 2^n*y := hh.1
      _ < 2^n*(2*3^k) := Nat.mul_lt_mul_of_pos_left hu (by positivity)
      _ = 3^k*2^(n+1) := by rw [pow_succ]; ring
  have hw : x ≤ (2^n*y)/(3^k) := (Nat.le_div_iff_mul_le hp).mpr (by
    rw [mul_comm x]; exact hh.1)
  have hv : (2^n*y)/(3^k) < x + 2^m := (Nat.div_lt_iff_lt_mul hp).mpr (by
    rw [add_mul,mul_comm x]; exact hh.2)
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo,hhi⟩,by omega,by omega,hb,hR,ht,?_⟩
  have hm' := tn_add m (n-m) x
  rw [Nat.add_sub_of_le hm, ht, (even_steps _ _).1] at hm'
  exact hm'



private theorem packet_order (k : ℕ) : orderOf (2 : ZMod (3^(k+1))) = 2*3^k := by
    have hd : 3 ∣ 3^(k+1) := dvd_pow_self 3 (Nat.succ_ne_zero k)
    have hm : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
    have hdiv : 2 ∣ orderOf (2 : ZMod (3^(k+1))) := by
      have h := orderOf_map_dvd (ZMod.castHom hd (ZMod 3)).toMonoidHom (2 : ZMod (3^(k+1)))
      change orderOf (ZMod.castHom hd (ZMod 3) 2) ∣ orderOf (2 : ZMod (3^(k+1))) at h
      rwa [map_ofNat, hm] at h
    have hsq : orderOf ((2 : ZMod (3^(k+1)))^2) = 3^k := by
      convert ZMod.orderOf_one_add_prime Nat.prime_three (by decide) k using 1
      norm_num
    rw [orderOf_pow_of_dvd (by decide) hdiv] at hsq
    exact (Nat.mul_div_cancel' hdiv).symm.trans (congrArg (2 * ·) hsq)

theorem pow_bij (k z : ℕ) (hz : z % 3 ≠ 0) :
    Set.BijOn (fun i : ℕ => 2^(i+1)*z % (3^(k+1))) (↑(range (2*3^k))) (↑(units k)) := by
  have hd : 3 ∣ 3^(k+1) := dvd_pow_self 3 (Nat.succ_ne_zero k)
  have hc : Nat.Coprime 3 z :=
    Nat.prime_three.coprime_iff_not_dvd.mpr (fun h => hz (Nat.mod_eq_zero_of_dvd h))
  have ht : Nat.Coprime 3 2 := by decide
  have ho : orderOf (2 : ZMod (3^(k+1))) = 2*3^k := packet_order k
  have hcard : (units k).card = 2*3^k := by
    have hu : units k = (range (3^(k+1))).filter (fun a => Nat.Coprime (3^(k+1)) a) := by
      ext a
      simp only [units, mem_filter, Nat.coprime_pow_left_iff (Nat.succ_pos k),
        Nat.prime_three.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero, ne_eq]
    rw [hu, ← Nat.totient_eq_card_coprime, Nat.totient_prime_pow_succ Nat.prime_three, mul_comm]
  let f := fun i : ℕ => 2^(i+1)*z % (3^(k+1))
  have hmap : Set.MapsTo f (↑(range (2*3^k))) (↑(units k)) := by
    intro i _
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
    dsimp only [f]
    rw [Nat.mod_mod_of_dvd _ hd]
    exact fun h => (Nat.prime_three.coprime_iff_not_dvd.mp
      ((ht.pow_right (i+1)).mul_right hc)) (Nat.dvd_of_mod_eq_zero h)
  have hinj : Set.InjOn f (↑(range (2*3^k))) := by
    intro i hi j hj hij
    change 2^(i+1)*z ≡ 2^(j+1)*z [MOD 3^(k+1)] at hij
    rw [pow_succ 2 i, pow_succ 2 j, mul_assoc, mul_assoc] at hij
    have hp := Nat.ModEq.cancel_right_of_coprime ((ht.mul_right hc).pow_left (k+1)) hij
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hp
    apply pow_injOn_Iio_orderOf (x := (2 : ZMod (3^(k+1)))) _ _ hp
    · rw [Set.mem_Iio, ho]
      exact mem_range.mp hi
    · rw [Set.mem_Iio, ho]
      exact mem_range.mp hj
  exact ⟨hmap, hinj, Finset.surjOn_of_injOn_of_card_le f hmap hinj (by rw [hcard, card_range])⟩


private theorem packet_pow (k a b : ℕ) :
    2^a ≡ 2^b [MOD 3^(k+1)] ↔ a ≡ b [MOD 2*3^k] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have ho : IsOfFinOrder (2 : ZMod (3^(k+1))) := by
    rw [← orderOf_pos_iff, packet_order]
    positivity
  rw [ho.pow_eq_pow_iff_modEq, packet_order]

theorem exShift (i M z v : ℕ) (hz : z % 3 ≠ 0) :
    ∃ t : ℕ, t < 2*3^i ∧ ∀ j : ℕ,
      2^M*z ≡ 2^(t+(2*3^i)*j)+3*v [MOD 3^(i+1)] := by
  have hd : 3 ∣ 3^(i+1) := dvd_pow_self 3 (Nat.succ_ne_zero i)
  let X := 2^M*z + (3^(i+1)-3)*v
  have hs : X + 3*v ≡ 2^M*z [MOD 3^(i+1)] := by
    unfold X Nat.ModEq
    rw [add_assoc, ← add_mul, Nat.sub_add_cancel (Nat.le_of_dvd (by positivity) hd),
      Nat.add_mul_mod_self_left]
  have hx : X % 3 ≠ 0 := by
    have e := hs.of_dvd hd
    unfold Nat.ModEq at e
    rw [Nat.add_mul_mod_self_left] at e
    rw [e]
    have hc : Nat.Coprime 3 z :=
      Nat.prime_three.coprime_iff_not_dvd.mpr (fun h => hz (Nat.mod_eq_zero_of_dvd h))
    have ht : Nat.Coprime 3 2 := by decide
    exact fun h => (Nat.prime_three.coprime_iff_not_dvd.mp
      ((ht.pow_right M).mul_right hc)) (Nat.dvd_of_mod_eq_zero h)
  have hmem : X % 3^(i+1) ∈ units i := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
    rwa [Nat.mod_mod_of_dvd _ hd]
  obtain ⟨r, _, he⟩ := (pow_bij i 1 (by decide)).2.2 hmem
  change 2^(r+1)*1 % (3^(i+1)) = X % 3^(i+1) at he
  rw [mul_one] at he
  have hr : 2^(r+1) ≡ X [MOD 3^(i+1)] := he
  refine ⟨(r+1) % (2*3^i), Nat.mod_lt _ (by positivity), ?_⟩
  intro j
  apply hs.symm.trans
  apply Nat.ModEq.add_right
  apply hr.symm.trans
  rw [packet_pow]
  unfold Nat.ModEq
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem shift_inj (i d t a b : ℕ)
    (he : 2^(t+(2*3^i)*a) ≡ 2^(t+(2*3^i)*b) [MOD 3^(i+1+d)]) :
    a % (3^d) = b % (3^d) := by
  rw [show i+1+d = i+d+1 by omega, packet_pow, pow_add, ← mul_assoc] at he
  have h := Nat.ModEq.add_left_cancel' t he
  exact Nat.ModEq.mul_left_cancel' (by positivity : 2*3^i ≠ 0) h



theorem f_mono (D r : ℕ) (hD : 0 < D) (hr : r ≤ D) {u v : ℕ} (h : u ≤ v) :
    f D r u ≤ f D r v := by
  have hdiv : u/D ≤ v/D := Nat.div_le_div_right h
  have htail (x : ℕ) : (x + r) - D = x - (D-r) := by
    conv_lhs => rhs; rw [← Nat.add_sub_of_le hr]
    rw [Nat.sub_add_eq, Nat.add_sub_cancel]
  simp only [f, htail]
  rcases hdiv.eq_or_lt with he | hl
  · have hu := Nat.mod_add_div u D
    have hv := Nat.mod_add_div v D
    rw [he] at hu ⊢
    omega
  · have hm := Nat.mul_le_mul_right r hl
    rw [Nat.succ_mul] at hm
    have hu := Nat.mod_lt u hD
    omega

private theorem residue_block (D w : ℕ) (hD : 0 < D) (R : Finset ℕ) (hR : R ⊆ range D)
    (g : ℕ → ℕ) (hi : ∀ a < w, ∀ b < w, g a % D = g b % D → a % D = b % D)
    (r l : ℕ) (hl : l ≤ D) (hw : r+l ≤ w) :
    (l + R.card) - D ≤ ((range l).filter fun a => g (r+a) % D ∈ R).card := by
  have hbad : ((range l).filter fun a => g (r+a) % D ∉ R).card ≤ ((range D) \ R).card := by
    refine card_le_card_of_injOn (fun a => g (r+a) % D) ?_ ?_
    · intro a ha
      exact mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ hD), (mem_filter.mp ha).2⟩
    · intro a ha b hb he
      have ha' := mem_range.mp (mem_filter.mp ha).1
      have hb' := mem_range.mp (mem_filter.mp hb).1
      have hmod : a % D = b % D :=
        Nat.ModEq.add_left_cancel' r (hi (r+a) (by omega) (r+b) (by omega) he)
      rwa [Nat.mod_eq_of_lt (ha'.trans_le hl), Nat.mod_eq_of_lt (hb'.trans_le hl)] at hmod
  rw [card_sdiff_of_subset hR, card_range] at hbad
  have hcard := card_filter_add_card_filter_not (s := range l) (fun a => g (r+a) % D ∈ R)
  rw [card_range] at hcard
  have hrc := card_le_card hR
  rw [card_range] at hrc
  omega

theorem residue_lower (D w : ℕ) (hD : 0 < D) (R : Finset ℕ) (hR : R ⊆ range D)
    (g : ℕ → ℕ) (hi : ∀ a < w, ∀ b < w, g a % D = g b % D → a % D = b % D) :
    f D R.card w ≤ ((range w).filter fun a => g a % D ∈ R).card := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hw : w < D
    · have h := residue_block D w hD R hR g hi 0 w hw.le (by omega)
      simpa only [f, Nat.div_eq_of_lt hw, Nat.mod_eq_of_lt hw, zero_mul, zero_add] using h
    · let m := w-D
      have hm : w = m+D := by unfold m; omega
      have hpre := ih m (by omega) (fun a ha b hb => hi a (by omega) b (by omega))
      have hlast := residue_block D w hD R hR g hi m D le_rfl hm.ge
      rw [Nat.add_sub_cancel_left] at hlast
      have hadd : f D R.card w = f D R.card m + R.card := by
        rw [hm, f, f, Nat.add_div_right _ hD, Nat.add_mod_right, Nat.succ_mul]
        omega
      rw [hadd, hm, Finset.card_filter, sum_range_add]
      rw [Finset.card_filter] at hpre hlast
      exact Nat.add_le_add hpre hlast

private theorem correct_tail (M z e t : ℕ) (he : e < M) (h : 2^M*z = 2^e + 3*t) :
    tn M t = z ∧ cnt M t = 1 := by
  obtain ⟨r,hr⟩ : ∃ r : ℕ, M = e+1+r := ⟨M-(e+1),by omega⟩
  have heq : 2^e * (2*(2^r*z)) = 2^e + 3*t := by
    conv_rhs => rw [← h,hr,pow_add,pow_succ]
    ring
  have hd : 2^e ∣ 3*t := by
    apply (Nat.dvd_add_right (dvd_refl (2^e))).mp
    rw [← heq]
    exact dvd_mul_right _ _
  have hc : Nat.Coprime (2^e) 3 := (by decide : Nat.Coprime 2 3).pow_left e
  obtain ⟨w, hw⟩ := hc.dvd_of_dvd_mul_left hd
  subst t
  have hodd : 2*(2^r*z) = 1+3*w := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^e by positivity)
    rw [heq]
    ring
  have hmod : w % 2 = 1 := by omega
  have hhalf : (3*w+1)/2 = 2^r*z := by omega
  rw [hr,tn_add (e+1),cnt_add (e+1),tn_add e 1,cnt_add e 1,
    (even_steps e w).1,(even_steps e w).2,(odd_step w hmod).1,(odd_step w hmod).2,
    hhalf,(even_steps r z).1,(even_steps r z).2]
  simp

theorem correct (h b M z e : ℕ) (hb : b < 2^h) (hz : 3^(cnt h b + 1) < z)
    (hM : 2 ≤ M) (he : e < M)
    (heq : 2^M*z ≡ 2^e+3*tn h b [MOD 3^(cnt h b+1)]) :
    ∃ u : ℕ, let x := b+2^h*u
             2^M*z = 2^e+3*tn h b + 3^(cnt h b+1)*u ∧ x ∈ pool (h+M) (cnt h b+1) z := by
  have hsmall : tn h b < 2*3^(cnt h b) := by
    by_contra! hbig
    have hu := (dyn_bound h b).2
    have hl := Nat.mul_le_mul_left (2^h) hbig
    have hlt := Nat.mul_lt_mul_of_pos_left hb (show 0 < 3^(cnt h b) by positivity)
    nlinarith only [hu,hl,hlt]
  have hlt : 2^e + 3*tn h b < 2^M*z := by
    have hz0 : 0 < z := lt_trans (by positivity) hz
    have h₁ : 2*2^e ≤ 2^M := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) he
    have h₂ : 2^M ≤ 2^M*z := Nat.le_mul_of_pos_right _ hz0
    have h₃ : 4*z ≤ 2^M*z :=
      Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hM)
    rw [pow_succ] at hz
    omega
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' hlt.le).mp heq.symm
  have hsum : 2^M*z = 2^e+3*tn h b + 3^(cnt h b+1)*u := by omega
  have hpos : 0 < u := by
    by_contra! hu0
    have hu' : u = 0 := by omega
    rw [hu',mul_zero] at hu
    omega
  let x := b+2^h*u
  obtain ⟨htx,hcx⟩ := translate h b u
  have ht : 2^M*z = 2^e + 3*tn h x := by
    unfold x
    rw [htx,hsum,pow_succ]
    ring
  obtain ⟨htail,hctail⟩ := correct_tail M z e (tn h x) he ht
  have htxz : tn (h+M) x = z := by rw [tn_add,htail]
  have hcnt : cnt (h+M) x = cnt h b + 1 := by
    rw [cnt_add,hctail]
    exact congrArg (· + 1) hcx
  have hxup := (dyn_bound (h+M) x).1
  rw [htxz] at hxup
  have hx : x ≤ 2^(h+M)*z := (Nat.le_mul_of_pos_left x (by positivity)).trans hxup
  have hx0 : 1 ≤ x := by unfold x; exact (show 0 < b+2^h*u by positivity)
  exact ⟨u,hsum, mem_filter.mpr ⟨mem_Icc.mpr ⟨hx0,hx⟩,htxz,hcnt⟩⟩

def gnum (r s j : ℕ) := 6*(j/2) + if j % 2 = 0 then r else s

lemma gaps (z : ℕ) (hz : z % 3 ≠ 0) :
    ∃ G : ℕ → ℕ, Function.Injective G ∧ ∀ j : ℕ,
    1 ≤ G j ∧ G j ≤ c j ∧ 2^(G j)*z % 9 ∈ ({4,7} : Finset ℕ) := by
  have hh : ∀ a : Fin 9, a.val % 3 ≠ 0 → ∃ r s : Fin 7, 0 < r.val ∧ r.val ≤ 4 ∧
      r.val < s.val ∧ 2^r.val*a.val % 9 ∈ ({4,7} : Finset ℕ) ∧
      2^s.val*a.val % 9 ∈ ({4,7} : Finset ℕ) := by decide
  obtain ⟨r,s,hr,h4,hrs,he,ho⟩ := hh ⟨z % 9,Nat.mod_lt _ (by decide)⟩
    (by simpa only [Nat.mod_mod_of_dvd z (by decide : 3 ∣ 9)] using hz)
  refine ⟨gnum r s, ?_, fun j => ?_⟩
  · intro j k heq
    unfold gnum at heq
    split_ifs at heq <;> omega
  · have hp : 2^(6*(j/2))*z ≡ z [MOD 9] := by
      rw [pow_mul]
      simpa using (((by decide : 2^6 ≡ 1 [MOD 9]).pow (j/2)).mul_right z)
    refine ⟨by unfold gnum; split <;> omega, by unfold gnum c; split <;> omega, ?_⟩
    unfold gnum
    rw [add_comm, pow_add, mul_assoc]
    have H := hp.trans (Nat.mod_mod z 9).symm
    split
    · exact (show 2^r.val * (2^(6*(j/2))*z) % 9 = _ from H.mul_left (2^r.val)) ▸ he
    · exact (show 2^s.val * (2^(6*(j/2))*z) % 9 = _ from H.mul_left (2^s.val)) ▸ ho

def pick (g z : ℕ) := (2^g*z-1)/3

lemma pick_ok {g z k : ℕ} (hg : 1 ≤ g) (hz : 3^(k+1) < z)
    (hu : 2^g*z % 9 ∈ ({4,7} : Finset ℕ)) :
    3^k < pick g z ∧ pick g z % 3 ≠ 0 ∧ 3*pick g z+1 = 2^g*z ∧ pick g z % 2 = 1 := by
  simp only [mem_insert, mem_singleton] at hu
  have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hg
  have he : 2 ∣ 2^g*z := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  rw [pow_succ] at hz
  have hbig := Nat.mul_le_mul_right z h2
  unfold pick
  omega

def total (N s m h i D r : ℕ) :=
  ∑ u : Fin s → Fin (N+1), f D r ((m - (h+cost u))/(2*3^i))

theorem total_step (N s m h i D r : ℕ) :
    total N (s+1) m h i D r =
      ∑ j : Fin (N+1), total N s (m-c j) h i D r := by
  unfold total
  rw [← (Fin.consEquiv (fun _ : Fin (s+1) => Fin (N+1))).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro u hu
  have e : cost ((Fin.consEquiv (fun _ : Fin (s+1) => Fin (N+1))) (j,u)) =
      c j + cost u := by
    unfold cost
    rw [Fin.sum_univ_succ]
    simp
  rw [e, Nat.sub_sub, show h + (c j + cost u) = c j + (h + cost u) by omega]

lemma total_small (N s m h i D r : ℕ) (_hD : 0 < D) (hr : r ≤ D) (hm : m ≤ h) :
    total N s m h i D r = 0 := by
  apply sum_eq_zero
  intro a ha
  rw [Nat.sub_eq_zero_of_le (by omega : m ≤ h + cost a)]
  simp [f,Nat.sub_eq_zero_of_le hr]

lemma step_ok (g z : ℕ) (hg : 1 ≤ g) (ho : pick g z % 2 = 1)
    (he : 3*pick g z+1 = 2^g*z) :
    tn g (pick g z) = z ∧ cnt g (pick g z) = 1 := by
  obtain ⟨l,rfl⟩ : ∃ l : ℕ, g = 1+l := ⟨g-1,by omega⟩
  have H := odd_step _ ho
  have ht : tn 1 (pick (1+l) z) = 2^l*z := by
    rw [H.1,he,pow_add,pow_one,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [tn_add 1 l, cnt_add 1 l,ht,H.2,(even_steps l z).1,(even_steps l z).2]
  exact ⟨rfl,rfl⟩

lemma last_unique (m r x a b : ℕ) (ha : a ≤ m) (hb : b ≤ m)
    (ca : cnt (m-a) x = r) (cb : cnt (m-b) x = r)
    (oa : tn (m-a) x % 2 = 1) (ob : tn (m-b) x % 2 = 1) : a = b := by
  have H : ∀ i j : ℕ, cnt i x = r → cnt j x = r → tn i x % 2 = 1 → j ≤ i := by
    intro i j hi hj ho
    by_contra! h
    obtain ⟨l,hl⟩ : ∃ l, j = i + (1+l) := ⟨j-i-1,by omega⟩
    rw [hl,cnt_add,cnt_add 1 l, (odd_step _ ho).2] at hj
    omega
  have := H _ _ ca cb oa
  have := H _ _ cb ca ob
  omega

def branch (m r z h b D : ℕ) (R : Finset ℕ) (g : ℕ) :=
  if g ≤ m then bag (m-g) r (pick g z) h b D R else ∅

lemma bag_mem {m k z h b D x : ℕ} {R : Finset ℕ} :
    x ∈ bag m k z h b D R ↔
    (1 ≤ x ∧ x ≤ 2^m*z) ∧ (tn m x = z ∧ cnt m x = k) ∧ x % (2^h) = b ∧ x % D ∈ R := by
  simp only [bag,pool,mem_filter,mem_Icc,and_assoc]

lemma branch_mem {m k z h b D x g : ℕ} {R : Finset ℕ}
    (hx : x ∈ branch m k z h b D R g) :
    g ≤ m ∧ x ∈ bag (m-g) k (pick g z) h b D R := by
  unfold branch at hx
  split at hx
  · exact ⟨by assumption,hx⟩
  · simp at hx

lemma branch_sum (N m r z h b D : ℕ) (R : Finset ℕ)
    (G : ℕ → ℕ) (hG : Function.Injective G)
    (hz : 3^(r+1) < z)
    (hg : ∀ j, 1 ≤ G j ∧ G j ≤ c j ∧ 2^(G j)*z % 9 ∈ ({4,7} : Finset ℕ)) :
    (∑ j : Fin (N+1), (branch m r z h b D R (G j)).card) ≤
      (bag m (r+1) z h b D R).card := by
  have H j := pick_ok (hg j).1 hz (hg j).2.2
  have hdis : (↑(univ : Finset (Fin (N+1))) : Set (Fin (N+1))).PairwiseDisjoint
      (fun j : Fin (N+1) => branch m r z h b D R (G j)) := by
    intro j hj l hl hne
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨hj',h1⟩ := branch_mem hx
    obtain ⟨hl',h2⟩ := branch_mem hy
    obtain ⟨_,⟨he,hc⟩,_⟩ := bag_mem.mp h1
    obtain ⟨_,⟨hf,hd⟩,_⟩ := bag_mem.mp h2
    exact hne (Fin.ext (hG (last_unique m r x _ _ hj' hl' hc hd
      (he.symm ▸ (H j).2.2.2) (hf.symm ▸ (H l).2.2.2))))
  rw [← card_biUnion hdis]
  apply card_le_card
  intro x hx
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
  obtain ⟨hle,hh⟩ := branch_mem hj
  obtain ⟨⟨hp,_⟩,⟨he,hc⟩,hx'⟩ := bag_mem.mp hh
  have hs := step_ok _ _ (hg j).1 (H j).2.2.2 (H j).2.2.1
  have ht : tn m x = z := by
    conv_lhs => arg 1; rw [← Nat.sub_add_cancel hle]
    rw [tn_add,he,hs.1]
  have hu : cnt m x = r+1 := by
    conv_lhs => arg 1; rw [← Nat.sub_add_cancel hle]
    rw [cnt_add,hc,he,hs.2]
  have hupp := (dyn_bound m x).1
  rw [ht] at hupp
  exact bag_mem.mpr ⟨⟨hp,le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hupp⟩,⟨ht,hu⟩,hx'⟩

lemma base (M h b z d : ℕ) (R : Finset ℕ) (hr : R ⊆ range (3^d))
    (hb : b < 2^h) (hz : 3^(cnt h b + 1) < z) (hu : z % 3 ≠ 0) :
    f (3^d) R.card (M/(2*3^(cnt h b))) ≤
      (bag (h+M) (cnt h b+1) z h b (3^d) R).card := by
  let i := cnt h b
  let q := 2*3^i
  let w := M/q
  have pq : 0 < q := by unfold q; positivity
  have rle : R.card ≤ 3^d := by simpa using card_le_card hr
  by_cases hw : w = 0
  · change f (3^d) R.card w ≤ _
    simp [hw,f,Nat.sub_eq_zero_of_le rle]
  have hM : 2 ≤ M := calc
    2 ≤ q := Nat.le_mul_of_pos_right _ (by positivity)
    _ ≤ q*w := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hw)
    _ ≤ M := Nat.mul_div_le _ _
  obtain ⟨t,ht,htj⟩ := exShift i M z (tn h b) hu
  let E := fun j : ℕ => t+q*j
  have e_lt (j : ℕ) (hj : j < w) : E j < M := by
    have H := Nat.mul_le_mul_left q (show j+1 ≤ w from hj)
    rw [Nat.mul_succ] at H
    exact lt_of_lt_of_le (show E j < q*w by change t < q at ht; unfold E; omega)
      (Nat.mul_div_le _ _)
  have hc : ∀ j : ℕ, ∃ u : ℕ, j < w →
        2^M*z = 2^(E j)+3*tn h b + 3^(i+1)*u ∧
        b+2^h*u ∈ pool (h+M) (i+1) z := by
    intro j
    by_cases hj : j < w
    · obtain ⟨u,hu'⟩ := correct h b M z (E j) hb hz hM (e_lt j hj) (htj j)
      exact ⟨u,fun _ => hu'⟩
    · exact ⟨0,fun h => False.elim (hj h)⟩
  choose u hU using hc
  let X := fun j : ℕ => b+2^h*u j
  have hi : ∀ a < w, ∀ b' < w, X a % 3^d = X b' % 3^d → a % 3^d = b' % 3^d := by
    intro a ha b' hb' he
    have hmod : 2^h*u a ≡ 2^h*u b' [MOD 3^d] :=
      Nat.ModEq.add_left_cancel (Nat.ModEq.refl b) he
    have hm : u a ≡ u b' [MOD 3^d] :=
      Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow d h) hmod
    have hn := hm.mul_left' (3^(i+1))
    rw [← pow_add] at hn
    have hx : 2^(E a)+3*tn h b + 3^(i+1)*u a ≡
        2^(E b')+3*tn h b + 3^(i+1)*u b' [MOD 3^(i+1+d)] := by
      rw [← (hU a ha).1,← (hU b' hb').1]
    exact shift_inj i d t a b' (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _)
      (Nat.ModEq.add_right_cancel hn hx))
  refine le_trans (residue_lower (3^d) w (by positivity) R hr X hi) ?_
  apply card_le_card_of_injOn X
  · intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨(hU j (mem_range.mp hj)).2,
      by rw [show X j = b+2^h*u j from rfl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb],hj'⟩
  · intro a ha b' hb' he
    have hu' : u a = u b' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^h)
      (Nat.add_left_cancel (show b+2^h*u a = b+2^h*u b' from he))
    have ea := (hU a (mem_range.mp (mem_filter.mp ha).1)).1
    rw [hu'] at ea
    have eb := (hU b' (mem_range.mp (mem_filter.mp hb').1)).1
    have e : 2^(E a) = 2^(E b') := by omega
    have he' : E a = E b' := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective e
    exact Nat.eq_of_mul_eq_mul_left pq (Nat.add_left_cancel he')

lemma accumulate (N s m h b z d : ℕ) (R : Finset ℕ) (hr : R ⊆ range (3^d))
    (hb : b < 2^h) (hz : 3^(cnt h b + 1 + s) < z) (hu : z % 3 ≠ 0) :
    total N s m h (cnt h b) (3^d) R.card ≤
      (bag m (cnt h b + 1 + s) z h b (3^d) R).card := by
  have hD : 0 < 3^d := by positivity
  have hr' : R.card ≤ 3^d := by simpa using card_le_card hr
  induction s generalizing m z with
  | zero =>
    by_cases hm : m ≤ h
    · rw [total_small _ _ _ _ _ _ _ hD hr' hm]
      exact Nat.zero_le _
    obtain ⟨M,rfl⟩ : ∃ M, m = h+M := ⟨m-h,by omega⟩
    simpa [total,cost] using base M h b z d R hr hb hz hu
  | succ s ih =>
    obtain ⟨G,hG,hg⟩ := gaps z hu
    rw [total_step]
    refine le_trans ?_ (branch_sum N m (cnt h b+1+s) z h b (3^d) R G hG hz hg)
    apply sum_le_sum
    intro j hj
    have H := pick_ok (k:=cnt h b+1+s) (hg j).1 hz (hg j).2.2
    have hc := (hg j).2.1
    unfold branch
    split
    · refine le_trans ?_ (ih (m-G j) _ H.1 H.2.1)
      apply sum_le_sum
      intro u _
      apply f_mono _ _ hD hr'
      apply Nat.div_le_div_right
      omega
    · rw [total_small _ _ _ _ _ _ _ hD hr' (by omega)]
      exact Nat.zero_le _

end PK

open PK


theorem Conjectures.Collatz.InverseCommonPacket : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let c : ℕ → ℕ := fun j => 6 * (j / 2) + 4 + 2 * (j % 2); ∀ n m k y : ℕ, m ≤ n → 0 < k → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → ∃ a : ℕ, ∀ h b d : ℕ, b < 2 ^ h → let i := ((Finset.range h).filter (fun j => Tn j b % 2 = 1)).card; i < k → ∀ R : Finset ℕ, R ⊆ Finset.range (3 ^ d) → let s := k - i - 1; let D := 3 ^ d; let f : ℕ → ℕ := fun w => (w / D) * R.card + ((w % D + R.card) - D); let P : (Fin s → Fin (m+1)) → ℕ := fun u => ∑ j : Fin s, c (u j).val; (∑ u : Fin s → Fin (m+1), f ((m - (h + P u)) / (2 * 3 ^ i))) ≤ ((I n).filter (fun x => a ≤ x ∧ x < a + 2 ^ m ∧ x % (2 ^ h) = b ∧ x % D ∈ R ∧ Tn m x = 2 ^ (n-m) * y ∧ Tn n x = y)).card)) := by
  classical
  intro T0 Tn0 I0 c0 n m k y hm hk hy hu hunit
  obtain ⟨a,ha⟩ := win n m k y hm hk hy hu
  refine ⟨a,?_⟩
  intro h b d hb i hi R hr
  have hei : cnt h b + 1 + (k-i-1) = k := by
    change cnt h b < k at hi
    change cnt h b + 1 + (k-cnt h b-1) = k
    omega
  have hz : 3^(cnt h b + 1 + (k-i-1)) < 2^(n-m)*y := by
    rw [hei]
    exact lt_of_lt_of_le hy (Nat.le_mul_of_pos_left _ (by positivity))
  have hz' : 2^(n-m)*y % 3 ≠ 0 := by
    have hp : Nat.Coprime 3 y := Nat.prime_three.coprime_iff_not_dvd.mpr
      (fun hh => hunit (Nat.mod_eq_zero_of_dvd hh))
    exact fun hh => (Nat.prime_three.coprime_iff_not_dvd.mp
      (((by decide : Nat.Coprime 3 2).pow_right (n-m)).mul_right hp))
        (Nat.dvd_of_mod_eq_zero hh)
  have hlo := accumulate m (k-i-1) m h b _ d R hr hb hz hz'
  rw [hei] at hlo
  exact le_trans hlo (card_le_card (ha h b (3^d) R))
