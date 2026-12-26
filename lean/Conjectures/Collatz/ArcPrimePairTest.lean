import Conjectures.Collatz.ArcMinimumSupport

private def primes27 : ℕ → Finset ℕ := fun s => (Finset.Ioc (2^(11*((s+24)/25))) (2^(12*((s+24)/25)))).filter Nat.Prime

private def pairs27 : ℕ → Finset (ℕ × ℕ) := fun s => (primes27 s ×ˢ primes27 s).filter (fun z => z.1 < z.2)

private theorem small27 (k : ℕ) (hk : 16 ≤ k) : 384 * (k+1) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private theorem primeCount27 (m : ℕ) (hm : 16 ≤ m) :
    2^(12*m) ≤ (Nat.primesLE (2^(12*m))).card * (12*m) := by
  have h4 : 4 ≤ (2:ℕ)^(12*m) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2 ≤ 12*m by omega)
  have h := Chebyshev.pi_ge_of_four_le h4
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : 0 < Real.log ((2^(12*m) : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < (2:ℕ)^(12*m) by omega))
  rw [div_le_iff₀ hlog, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, ← mul_assoc] at h
  have ht := (mul_le_mul_iff_left₀ h2).mp h
  rw [Nat.primesLE_card_eq_primeCounting]
  exact_mod_cast ht

private theorem pairCount27 (L : Finset ℕ) (hL : 2 ≤ L.card) :
    L.card^2 ≤ 4 * ((L ×ˢ L).filter (fun z => z.1 < z.2)).card := by
  let P := (L ×ˢ L).filter (fun z => z.1 < z.2)
  have sub : L ×ˢ L ⊆ P ∪ P.image Prod.swap ∪ L.image (fun t => (t,t)) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
    rcases lt_trichotomy x y with h|h|h
    · exact Finset.mem_union_left _ <| Finset.mem_union_left _ <|
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,h⟩
    · subst y
      exact Finset.mem_union_right _ <| Finset.mem_image.mpr ⟨x,hx,rfl⟩
    · exact Finset.mem_union_left _ <| Finset.mem_union_right _ <|
        Finset.mem_image.mpr ⟨(y,x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy,hx⟩,h⟩,rfl⟩
  have ht : (L ×ˢ L).card ≤ P.card + P.card + L.card :=
    (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_image_le _)) Finset.card_image_le))
  rw [Finset.card_product] at ht
  change L.card^2 ≤ 4 * P.card
  nlinarith

private theorem lowerCount27 (s m k : ℕ) (heq : m = (s+24)/25)
    (hm : 256 ≤ m) (hk : k = m/16) :
    2^(12*m) ≤ (primes27 s).card * 2^k := by
  have hk' : 24*m ≤ 2^k := by
    have ht := small27 k (by omega)
    omega
  have hlow : 2^(11*m) * (24*m) ≤ 2^(12*m) := by
    calc
      _ ≤ 2^(11*m) * (2:ℕ)^m := Nat.mul_le_mul_left _
        (hk'.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      _ = _ := by rw [← pow_add, show 11*m+m=12*m by omega]
  have sub : Nat.primesLE (2^(12*m)) ⊆ primes27 s ∪ Finset.Icc 1 (2^(11*m)) := by
    intro x hx
    obtain ⟨hxp,hx'⟩ := Nat.mem_primesLE.mp hx
    by_cases h : 2^(11*m) < x
    · apply Finset.mem_union_left
      unfold primes27
      rw [← heq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h,hxp⟩,hx'⟩
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hx'.one_le, not_lt.mp h⟩)
  have hcard := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  have hi := (primeCount27 m (by omega)).trans (Nat.mul_le_mul_right (12*m) hcard)
  apply le_trans _ (Nat.mul_le_mul_left (primes27 s).card hk')
  linarith only [hi,hlow]

private theorem many27 : ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
    2^20 * (1408 ^ 20 * 2 ^ 10 * (2^s)^19) < (pairs27 s).card ^ 20 := by
  refine ⟨6400, ?_⟩
  intro s hs
  let m := (s+24)/25
  let k := m/16
  have hm : 256 ≤ m := by unfold m; omega
  have hk : k = m/16 := rfl
  have hlo := lowerCount27 s m k rfl hm hk
  have hl : 2 ≤ (primes27 s).card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^k by positivity)
    apply le_trans _ hlo
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp : (primes27 s).card^2 ≤ 4*(pairs27 s).card :=
    pairCount27 _ hl
  have h1 : 2^(480*m) ≤ (pairs27 s).card^20 * 2^(40+40*k) := by
    have hsq := Nat.pow_le_pow_left hlo 2
    rw [mul_pow] at hsq
    have h := Nat.pow_le_pow_left
      (hsq.trans (Nat.mul_le_mul_right ((2^k)^2) hp)) 20
    calc
      _ = ((2^(12*m))^2)^20 := by rw [← pow_mul, ← pow_mul, show 480*m = 12*m*(2*20) by omega]
      _ ≤ _ := h
      _ = _ := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add, show 40*k=k*(2*20) by omega,
          show 4^20 = (2:ℕ)^40 by decide]
        rw [mul_comm (2^40) ((pairs27 s).card^20), mul_assoc]
  have h2 : 2^20 * (1408 ^ 20 * 2 ^ 10 * (2^s)^19) ≤ 2^(250+19*s) := by
    rw [← mul_assoc, ← pow_mul, pow_add, Nat.mul_comm 19 s]
    exact Nat.mul_le_mul_right _ (by decide)
  apply Nat.lt_of_mul_lt_mul_right
  apply lt_of_lt_of_le _ h1
  apply lt_of_le_of_lt (Nat.mul_le_mul_right (2^(40+40*k)) h2)
  rw [← pow_add]
  have hs' : s ≤ 25*m := by unfold m; omega
  exact Nat.pow_lt_pow_right (by decide) (by omega)

private def T27 : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def hOK27 : ℕ → ℕ → Prop := fun D h => D ≤ h ∧ h < 2 * D ∧ 3 ≤ h ∧ h % 4 = 3

private def C27 : ℕ → ℕ := fun h => (3*h+1)/2

open scoped Classical in
private noncomputable def X27 : ℕ → ℕ → ℕ → Finset ℕ := fun k h t =>
  (Finset.Ioo h (2*h)).filter (fun x => Odd x ∧ ∃ m : ℕ, 0 < m ∧ k ≤ m ∧ m ≤ t ∧
    T27^[m] x = h ∧ ∀ i : ℕ, i ≤ m → h ≤ T27^[i] x)

private theorem orbitBound27 (K : ℕ) :
    ∃ M : ℕ, ∀ h ≤ K, ∀ p : ℕ, 0 < p → T27^[p] h = h → ∀ i, T27^[i] h ≤ M := by
  classical
  have aux (h : ℕ) : ∃ M : ℕ, ∀ p : ℕ, 0 < p → T27^[p] h = h → ∀ i, T27^[i] h ≤ M := by
    by_cases hb : ∃ p : ℕ, 0 < p ∧ T27^[p] h = h
    · obtain ⟨p,hp,he⟩ := hb
      have hx : Function.IsPeriodicPt T27 p h := he
      refine ⟨(Finset.range p).sup (fun i => T27^[i] h), fun _ _ _ i => ?_⟩
      exact (hx.iterate_mod_apply i).symm.trans_le
        (Finset.le_sup (f := fun j => T27^[j] h) (Finset.mem_range.mpr (Nat.mod_lt i hp)))
    · exact ⟨0,fun p hp he => (hb ⟨p,hp,he⟩).elim⟩
  choose b hb using aux
  refine ⟨(Finset.range (K+1)).sup b, fun h hh p hp he i => ?_⟩
  exact (hb h p hp he i).trans (Finset.le_sup (f := b) (Finset.mem_range.mpr (by omega)))

private theorem center27 :
    (∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → T27^[p] x = x → x ≤ M) ↔
    (∃ S : ℕ, ∀ s h t : ℕ, S ≤ s → hOK27 (2^s) h → C27 h ∉ X27 s h t) := by
  classical
  constructor
  · rintro ⟨M,hM⟩
    refine ⟨Nat.log 2 M + 1, ?_⟩
    intro s h t hs hgood hit
    obtain ⟨hl,_,hh,hmod⟩ := hgood
    obtain ⟨_,_,m,hm,_,_,he,_⟩ := Finset.mem_filter.mp hit
    have hstep : T27 h = C27 h := ite_eq_right (by omega : h % 2 ≠ 0)
    have hloop : T27^[m+1] h = h := by
      rw [Function.iterate_succ_apply,hstep,he]
    have hle := hM h (m+1) (by omega) (by omega) hloop
    have hlt := Nat.lt_pow_of_log_lt (by decide : 1 < 2) (show Nat.log 2 M < s from hs)
    omega
  · rintro ⟨S,hS⟩
    obtain ⟨M,hM⟩ := orbitBound27 (2^S+2)
    refine ⟨M, ?_⟩
    intro x p hx hp he
    have hxper : Function.IsPeriodicPt T27 p x := he
    have hex : ∃ h : ℕ, ∃ i : ℕ, T27^[i] x = h := ⟨x,0,rfl⟩
    let h := Nat.find hex
    obtain ⟨i,hi⟩ : ∃ i : ℕ, T27^[i] x = h := Nat.find_spec hex
    have hmin (j : ℕ) : h ≤ T27^[j] h := by
      apply Nat.find_min' hex
      exact ⟨j+i, by rw [Function.iterate_add_apply,hi]⟩
    have hper : T27^[p] h = h := by
      rw [← hi, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, he]
    have hle : h ≤ 2^S + 2 := by
      by_contra hbig
      have h3 : 3 ≤ h := by have hh : 0 ≤ (2:ℕ)^S := Nat.zero_le _; omega
      have ha : h ≤ T27 h := hmin 1
      have hb : h ≤ T27 (T27 h) := hmin 2
      have hmod : h % 4 = 3 := by
        unfold T27 at ha hb
        split_ifs at ha hb <;> omega
      have hstep : T27 h = C27 h := ite_eq_right (by omega : h % 2 ≠ 0)
      let s := Nat.log 2 h
      have hs : S ≤ s := Nat.le_log_of_pow_le (by decide) (by omega)
      have hgood : hOK27 (2^s) h := by
        refine ⟨Nat.pow_log_le_self 2 (by omega), ?_, h3, hmod⟩
        rw [Nat.mul_comm, ← Nat.pow_succ]
        exact Nat.lt_pow_succ_log_self (by decide) _
      let m := (s+2)*p - 1
      have hlen : s+2 ≤ (s+2)*p := Nat.le_mul_of_pos_right _ hp
      apply hS s h m hs hgood
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ioo.mpr ?_, ?_, m, ?_, ?_, le_rfl, ?_, ?_⟩
      · unfold C27
        omega
      · exact ⟨(C27 h)/2, by unfold C27; omega⟩
      · unfold m
        omega
      · unfold m
        omega
      · rw [← hstep, ← Function.iterate_succ_apply, show m.succ = (s+2)*p by unfold m; omega]
        exact (show Function.IsPeriodicPt T27 p h from hper).const_mul (s+2)
      · intro j _
        rw [← hstep, ← Function.iterate_succ_apply]
        exact hmin _
    have hi' : i ≤ (i+1)*p := Nat.le_succ i |>.trans (Nat.le_mul_of_pos_right _ hp)
    have hback : T27^[(i+1)*p-i] h = x := by
      rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel hi']
      exact hxper.const_mul (i+1)
    exact hback.symm.trans_le (hM h hle p hp hper _)

private theorem uniquePair27 (s h x c : ℕ) (hh : h < 2 * 2^s) (hx : x < 2*h)
    (hc : c < 2*h) (hne : x ≠ c) (z w : ℕ × ℕ) (hz : z ∈ pairs27 s)
    (hw : w ∈ pairs27 s) (ez : x % (z.1*z.2) = c % (z.1*z.2))
    (ew : x % (w.1*w.2) = c % (w.1*w.2)) : z = w := by
  simp only [pairs27, primes27, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hz hw
  obtain ⟨⟨⟨⟨ha, hau⟩, hpa⟩, ⟨⟨hb, _⟩, hpb⟩⟩, hab⟩ := hz
  obtain ⟨⟨⟨⟨hf, _⟩, hpf⟩, ⟨⟨hg, _⟩, hpg⟩⟩, hfg⟩ := hw
  have hs : 0 < s := by
    cases s with
    | zero => simp at ha hau; omega
    | succ => omega
  have mem (r : ℕ) (hr : 2^(11*((s+24)/25)) < r) (hp : Nat.Prime r)
      (hd : r ∣ w.1*w.2) : z.1 = r ∨ z.2 = r := by
    by_contra! hbad
    have hcop : Nat.Coprime (z.1*z.2) r :=
      ((Nat.coprime_primes hpa hp).mpr hbad.1).mul_left
        ((Nat.coprime_primes hpb hp).mpr hbad.2)
    have hm : x ≡ c [MOD z.1*z.2*r] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨ez, Nat.ModEq.of_dvd hd ew⟩
    let j := 11*((s+24)/25)
    have he : s+2 ≤ j+j+j := by unfold j; omega
    have hbnd : 2*h < z.1*z.2*r := by
      calc
        2*h < 2^(s+2) := by rw [pow_add]; omega
        _ ≤ 2^(j+j+j) := Nat.pow_le_pow_right (by decide) he
        _ = 2^j * 2^j * 2^j := by rw [pow_add, pow_add]
        _ ≤ z.1*z.2*r := Nat.mul_le_mul (Nat.mul_le_mul ha.le hb.le) hr.le
    exact hne (hm.eq_of_lt_of_lt (hx.trans hbnd) (hc.trans hbnd))
  have hf' := mem w.1 hf hpf (dvd_mul_right _ _)
  have hg' := mem w.2 hg hpg (dvd_mul_left _ _)
  exact Prod.ext (by omega) (by omega)


private theorem short27 (D h x y : ℕ) (_h0 : 0 < D) (_hh : h < 2 * D)
    (hx : h < x ∧ x < 2*h) (hy : h < y ∧ y < 2*h)
    (hm : x % D = y % D) (he : (x-h)/D = (y-h)/D) : x = y := by
  have h1 : x ≡ y [MOD D] := hm
  have h2 : x-h ≡ y-h [MOD D] := by
    apply Nat.ModEq.add_left_cancel' h
    rwa [Nat.add_sub_of_le hx.1.le, Nat.add_sub_of_le hy.1.le]
  have hx' := Nat.mod_add_div (x-h) D
  rw [show (x-h) % D=(y-h) % D from h2,he,Nat.mod_add_div] at hx'
  omega

private theorem size27 (s h t : ℕ) (hh : hOK27 (2^s) h) :
    (X27 s h t).card ^ 20 ≤ 1408 ^ 20 * 2 ^ 10 * (2^s)^19 := by
  classical
  let D : ℕ := 2^s
  have hd : 0 < D := by unfold D; positivity
  have hs : h < 2*D := hh.2.1
  let eligible := fun v : ℕ => ∃ m : ℕ, 0 < m ∧
        (∀ j ≤ m, T27^[m] v ≤ T27^[j] v) ∧ v ≤ 2 * T27^[m] v ∧
        (m < s → v ≤ T27^[m] v + 1 * 1 * m)
  let A := (Finset.range D).filter (fun r => ∃ v, eligible v ∧ v % D = r)
  have bound : A.card ^ 20 * D ≤ 2^10 * (704 * D)^20 := by
    have z := Conjectures.Collatz.ArcMinimumSupport 1 1 s (by decide)
    simp only [one_mul] at z
    simp only [A, D, eligible, one_mul]
    exact z
  have small : (X27 s h t).card ≤ A.card * 2 := by
    have sub : (X27 s h t).card ≤ (A ×ˢ Finset.range 2).card := by
      apply Finset.card_le_card_of_injOn (fun x => (x % D,(x-h)/D))
      · intro x hx
        obtain ⟨hi,_,m,hm,hsm,_,he,hmin⟩ := Finset.mem_filter.mp hx
        obtain ⟨hlo,hhi⟩ := Finset.mem_Ioo.mp hi
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hd),
          x, ⟨m,hm,?_,?_,?_⟩,rfl⟩,Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr ?_)⟩
        · rw [he]; exact hmin
        · rw [he]; exact hhi.le
        · intro hz; exact (Nat.not_lt_of_le hsm hz).elim
        · omega
      · intro x hx y hy he
        exact short27 D h x y hd hs (Finset.mem_Ioo.mp (Finset.mem_filter.mp hx).1)
          (Finset.mem_Ioo.mp (Finset.mem_filter.mp hy).1) (congrArg Prod.fst he) (congrArg Prod.snd he)
    simpa using sub
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    _ ≤ (A.card*2)^20 * D := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left small 20)
    _ = 2^20 * (A.card ^ 20 * D) := by ring
    _ ≤ 2^20 * (2^10 * (704*D)^20) := Nat.mul_le_mul_left _ bound
    _ = 1408^20 * 2^10 * D^19 * D := by ring

open scoped Classical in
private noncomputable def B27 (s h t : ℕ) :=
  ((pairs27 s).filter (fun z => ∃ x ∈ X27 s h t, x % (z.1*z.2) = C27 h % (z.1*z.2))).card

private theorem hit27 {s h t : ℕ} (hc : C27 h ∈ X27 s h t) : B27 s h t = (pairs27 s).card := by
  unfold B27
  rw [Finset.filter_true_of_mem (fun z _ => ⟨_,hc,rfl⟩)]

private theorem away27 {s h t : ℕ} (hh : hOK27 (2^s) h) (hc : C27 h ∉ X27 s h t) :
    B27 s h t ^ 20 ≤ 1408 ^ 20 * 2 ^ 10 * (2^s)^19 := by
  classical
  apply le_trans _ (size27 s h t hh)
  apply Nat.pow_le_pow_left
  let E := (pairs27 s).filter (fun z => ∃ x ∈ X27 s h t, x % (z.1*z.2) = C27 h % (z.1*z.2))
  have he : ∀ z ∈ E, ∃ x ∈ X27 s h t, x % (z.1*z.2) = C27 h % (z.1*z.2) :=
    fun _ he => (Finset.mem_filter.mp he).2
  choose! f hf hmod using he
  apply Finset.card_le_card_of_injOn f (fun z hz => hf z hz)
  intro z hz w hw eq
  have hx := (Finset.mem_Ioo.mp (Finset.mem_filter.mp (hf z hz)).1).2
  have cc : C27 h < 2*h := by
    have := hh.2.2.1
    unfold C27
    omega
  have hn : f z ≠ C27 h := fun h' => hc (h' ▸ hf z hz)
  exact uniquePair27 s h (f z) (C27 h) hh.2.1 hx cc hn z w
    (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hw).1 (hmod z hz) (by rw [eq];exact hmod w hw)

theorem Conjectures.Collatz.ArcPrimePairTest : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2;
    let hOK : ℕ → ℕ → Prop := fun D h => D ≤ h ∧ h < 2 * D ∧ 3 ≤ h ∧ h % 4 = 3;
    let C : ℕ → ℕ := fun h => (3*h+1)/2;
    let X : ℕ → ℕ → ℕ → Finset ℕ := fun k h t =>
      (Finset.Ioo h (2*h)).filter (fun x => Odd x ∧ ∃ m : ℕ, 0 < m ∧ k ≤ m ∧ m ≤ t ∧
        T^[m] x = h ∧ ∀ i : ℕ, i ≤ m → h ≤ T^[i] x);
    
    let L : ℕ → Finset ℕ := fun s => (Finset.Ioc (2^(11*((s+24)/25))) (2^(12*((s+24)/25)))).filter Nat.Prime;
    let P : ℕ → Finset (ℕ × ℕ) := fun s => (L s ×ˢ L s).filter (fun z => z.1 < z.2);
    let B : ℕ → ℕ → ℕ → ℕ := fun s h t => ((P s).filter (fun z => ∃ x ∈ X s h t,
      x % (z.1*z.2) = C h % (z.1*z.2))).card;
    
    (∀ s h t : ℕ, hOK (2^s) h →
      let I : ℕ := if C h ∈ X s h t then (P s).card else 0;
      I ≤ B s h t ∧ ((B s h t - I) : ℕ) ^ 20 ≤ 1408 ^ 20 * 2 ^ 10 * (2^s)^19) ∧
    ((∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → T^[p] x = x → x ≤ M) ↔ (∃ S : ℕ, ∀ s h t : ℕ, S ≤ s → hOK (2^s) h → 2 * B s h t < (P s).card)))) := by
  -- Collatz round 4, arc-prime-pair-test. Apply ArcMinimumSupport with k=B=1.
  classical
  intro T hOK C X L P B
  constructor
  · intro s h t hh I
    by_cases hc : C27 h ∈ X27 s h t
    · have hi : I = B s h t := (if_pos hc).trans (hit27 hc).symm
      rw [hi, Nat.sub_self, zero_pow (by decide : (20 : ℕ) ≠ 0)]
      exact ⟨le_rfl, Nat.zero_le _⟩
    · have hi : I = 0 := if_neg hc
      rw [hi, Nat.sub_zero]
      exact ⟨Nat.zero_le _, away27 hh hc⟩
  · refine center27.trans ⟨?_, ?_⟩
    · rintro ⟨s₀,h₀⟩
      obtain ⟨s₁,h₁⟩ := many27
      refine ⟨max s₀ s₁, fun s h t hs hh => ?_⟩
      have ha := away27 hh (h₀ s h t (le_of_max_le_left hs) hh)
      have ht := lt_of_le_of_lt (Nat.mul_le_mul_left (2^20) ha) (h₁ s (le_of_max_le_right hs))
      rw [← mul_pow] at ht
      exact lt_of_not_ge fun he => (Nat.not_le_of_lt ht) (Nat.pow_le_pow_left he _)
    · rintro ⟨s₀,h₀⟩
      refine ⟨s₀, fun s h t hs hh hc => ?_⟩
      have ha : 2 * B27 s h t < (pairs27 s).card := h₀ s h t hs hh
      rw [hit27 hc] at ha
      omega
