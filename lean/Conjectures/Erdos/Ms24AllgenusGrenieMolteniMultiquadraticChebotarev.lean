import Mathlib

private theorem gmThreshold (m N : ℕ) (hn : 1 ≤ N) (hf : m.factorial ≤ N) :
  ∀ η : ℝ, 0 < η → η ≤ 1 →
    Real.exp (3 * (4 : ℝ) ^ (3 / η)) ≤ (N : ℝ) →
    let X : ℕ := Nat.floor ((N : ℝ) ^ η)
    2 ≤ X ∧
    576 * (4 : ℝ) ^ m * (Real.log (2 * (N : ℝ) * (X : ℝ))) ^ 4 ≤ (X : ℝ) := by
    have l2 := Real.log_two_gt_d9
    have u2 := Real.log_two_lt_d9
    intro η he he1 hN X
    let u := 3 / η
    let C := (4:ℝ)^u
    let L := Real.log N
    let Y := (N:ℝ)^η
    have np : 0 < (N:ℝ) := by exact_mod_cast hn
    have up : 3 ≤ u := (le_div_iff₀ he).mpr (by linarith)
    have ue : u * η = 3 := div_mul_cancel₀ _ he.ne'
    have cp : 0 < C := by unfold C; positivity
    have lc : Real.log C = u * Real.log 4 := Real.log_rpow (by norm_num) _
    have l4 : Real.log 4 = 2 * Real.log 2 := by
      convert Real.log_pow (2:ℝ) 2 using 1 <;> norm_num
    have cquad : 7*u^2 ≤ C := by
      have h := Real.add_one_le_exp ((u-3)*Real.log 2)
      have e : u/3 ≤ Real.exp ((u-3)*Real.log 2) := by nlinarith
      have eq : C = 64 * Real.exp ((u-3)*Real.log 2)^2 := by
        rw [← Real.exp_log cp, lc, l4, ← Real.exp_nat_mul, show (64:ℝ) = Real.exp (6*Real.log 2) by
          rw [show (6:ℝ) = (6:ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_num,
          ← Real.exp_add]
        congr 1
        push_cast; ring
      rw [eq]
      nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ u/3) e 2]
    have cl : 3*C ≤ L := (Real.le_log_iff_exp_le np).mpr hN
    have lp : 0 < L := by linarith
    have eth : 63*u ≤ η*L := by
      have hh := mul_le_mul_of_nonneg_left (show 21*u^2 ≤ L by linarith) he.le
      linarith only [hh, show u*η*u = 3*u by rw [ue]]
    have yl : Real.log Y = η*L := Real.log_rpow np _
    have yp : 0 < Y := by unfold Y; positivity
    have y4 : 4 ≤ Y := (Real.log_le_log_iff (by norm_num) yp).mp (by rw [yl,l4]; linarith)
    have fx : (X:ℝ) ≤ Y := Nat.floor_le yp.le
    have fy : Y < (X:ℝ)+1 := Nat.lt_floor_add_one Y
    have xp : (2:ℝ) ≤ X := by linarith
    refine ⟨by exact_mod_cast xp, ?_⟩
    have fpos : 0 < (m.factorial : ℝ) := by positivity
    have fbound : (m.factorial:ℝ) ≤ N := by exact_mod_cast hf
    have powb : C^m ≤ Real.exp C * (N:ℝ) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left fbound (Real.exp_pos C).le)
      exact (div_le_iff₀ fpos).mp (Real.pow_div_factorial_le_exp C cp.le m)
    have ml : (m:ℝ) * Real.log 4 ≤ 4/9*(η*L) := by
      have h := Real.log_le_log (by positivity) powb
      rw [Real.log_pow, lc, Real.log_mul (Real.exp_pos _).ne' np.ne', Real.log_exp] at h
      change _ ≤ C + L at h
      have hh := mul_le_mul_of_nonneg_left h he.le
      have eq : η * ((m:ℝ) * (u * Real.log 4)) = 3 * ((m:ℝ)*Real.log 4) := by
        linear_combination ((m:ℝ)*Real.log 4) * ue
      linarith [mul_le_mul_of_nonneg_left cl he.le]
    have logL : Real.log L ≤ η*L/12 := by
      have tang := Real.log_le_sub_one_of_pos (show 0 < L/(3*C) by positivity)
      rw [Real.log_div lp.ne' (by positivity), Real.log_mul (by norm_num) cp.ne',lc,l4] at tang
      have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
      have ratio : L/(3*C) ≤ η*L/24 := by
        apply (div_le_iff₀ (by positivity)).mpr
        have hh : 8 ≤ η*C := by
          have h := mul_le_mul_of_nonneg_left cquad he.le
          linarith only [h, up, show u*η*u = 3*u by rw [ue]]
        linarith only [mul_le_mul_of_nonneg_right hh lp.le]
      linarith only [tang,h3,ratio,eth,up,mul_le_mul_of_nonneg_left u2.le (show 0 ≤ u by linarith only [up])]
    have yn : Y ≤ N := (Real.log_le_log_iff yp np).mp (by rw [yl]; exact mul_le_of_le_one_left lp.le he1)
    have xn := fx.trans yn
    have lb : Real.log (2*N*X) ≤ 3*L := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) np.ne']
      unfold L
      linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) (xp.trans xn), Real.log_le_log (by linarith : (0:ℝ) < X) xn]
    have bn : 0 ≤ Real.log (2*N*X) := Real.log_nonneg (by nlinarith only [xp,xn])
    have hmain : 1152 * (4:ℝ)^m * (3*L)^4 ≤ Y := by
      apply (Real.log_le_log_iff (by positivity) yp).mp
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) lp.ne', yl]
      have k := Real.log_le_log (by norm_num : (0:ℝ) < 1152) (by norm_num : (1152:ℝ) ≤ 2^11)
      rw [Real.log_pow] at k
      norm_num at k ⊢
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
    have hfinal := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bn lb 4) (by positivity : (0:ℝ) ≤ 1152*4^m)
    linarith

theorem Conjectures.Erdos.Ms24AllgenusGrenieMolteniMultiquadraticChebotarev : (letI := Classical.propDecidable;
(∀ (m : ℕ) (p : Fin m → ℕ),
  (∀ i : Fin m, Nat.Prime (p i)) →
  (∀ i : Fin m, p i ≠ 2) →
  Function.Injective p →
  let Q : ℕ := 8 * Finset.univ.prod p
  Nat.totient Q = 4 * Finset.univ.prod (fun i : Fin m => p i - 1) ∧
  ∀ (σ : Bool) (r₈ : Fin 4) (F : Finset (Fin m)),
    let sgn : ℤ := if σ then -1 else 1
    let tagSet : Finset ℕ := (Finset.range Q).filter (fun q =>
      Nat.Coprime q Q ∧
      ((sgn * (q : ℤ) : ℤ) : ZMod 8) = ((2 * r₈.val + 1 : ℕ) : ZMod 8) ∧
      ∀ i : Fin m, i ∈ F ↔ ¬ IsSquare ((sgn * (q : ℤ) : ℤ) : ZMod (p i)))
    tagSet.card = Finset.univ.prod (fun i : Fin m => (p i - 1) / 2) ∧
    (tagSet.card : ℝ) / (Nat.totient Q : ℝ) = 1 / (4 * (2 : ℝ) ^ m)) ∧
(∀ (m N : ℕ) (p : Fin m → ℕ),
  (∀ i : Fin m, Nat.Prime (p i)) →
  (∀ i : Fin m, p i ≠ 2) →
  Function.Injective p →
  1 ≤ N →
  Finset.univ.prod p ∣ N →
  let Q : ℕ := 8 * Finset.univ.prod p
  let cond2 : Bool → Bool → ℕ := fun e₁ e₂ => if e₂ then 8 else if e₁ then 4 else 1
  let cond : Bool → Bool → Finset (Fin m) → ℕ := fun e₁ e₂ S => cond2 e₁ e₂ * S.prod p
  ((Finset.univ : Finset (Bool × Bool × Finset (Fin m))).sum
      (fun x => Real.log (cond x.1 x.2.1 x.2.2 : ℝ))) / (4 * (2 : ℝ) ^ m) =
    2 * Real.log 2 + (1 / 2 : ℝ) * Finset.univ.sum (fun i : Fin m => Real.log (p i : ℝ)) ∧
  2 * Real.log 2 + (1 / 2 : ℝ) * Finset.univ.sum (fun i : Fin m => Real.log (p i : ℝ)) <
    Real.log (Q : ℝ) ∧
  Real.log (Q : ℝ) ≤ Real.log (8 * (N : ℝ))) ∧
(let li : ℝ → ℝ := fun t =>
   intervalIntegral (fun u : ℝ => (1 : ℝ) / Real.log u) (2 : ℝ) t MeasureTheory.volume
 (∀ (X : ℕ), 2 ≤ X →
   (X : ℝ) ≤ (li (2 * (X : ℝ)) - li (X : ℝ)) * Real.log (2 * (X : ℝ))) ∧
 (∀ (m N X : ℕ), 1 ≤ N → 2 ≤ X →
   576 * (4 : ℝ) ^ m * (Real.log (2 * (N : ℝ) * (X : ℝ))) ^ 4 ≤ (X : ℝ) →
   6 ≤ Real.log (X : ℝ) ∧
   Real.log (8 * (N : ℝ)) ≤ Real.log (2 * (N : ℝ) * (X : ℝ)) ∧
   ∀ t : ℝ, t = (X : ℝ) ∨ t = 2 * (X : ℝ) →
     (1 / (2 * Real.pi) + 3 / Real.log t) * Real.log (8 * (N : ℝ)) +
       Real.log t / (8 * Real.pi) + 1 / (4 * Real.pi) + 6 / Real.log t ≤
       Real.log (2 * (N : ℝ) * (X : ℝ)))) ∧
(∀ (m N : ℕ) (p : Fin m → ℕ),
  (∀ i : Fin m, Nat.Prime (p i)) →
  (∀ i : Fin m, p i ≠ 2) →
  Function.Injective p →
  1 ≤ N →
  Finset.univ.prod p ∣ N →
  Nat.factorial m ≤ N ∧
  ∀ η : ℝ, 0 < η → η ≤ 1 →
    Real.exp (3 * (4 : ℝ) ^ (3 / η)) ≤ (N : ℝ) →
    let X : ℕ := Nat.floor ((N : ℝ) ^ η)
    2 ≤ X ∧
    576 * (4 : ℝ) ^ m * (Real.log (2 * (N : ℝ) * (X : ℝ))) ^ 4 ≤ (X : ℝ))) := by
  classical
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have factBound (s : Finset ℕ) (hs : ∀ x ∈ s, 0 < x) :
      s.card.factorial ≤ ∏ x ∈ s, x := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases h : s.Nonempty
      · let a := s.max' h
        have ha : a ∈ s := s.max'_mem h
        have hc : s.card ≤ a := by
          have sub : s ⊆ Finset.Icc 1 a := fun x hx =>
            Finset.mem_Icc.mpr ⟨hs x hx, Finset.le_max' s x hx⟩
          simpa using Finset.card_le_card sub
        have he := ih (s.erase a) (Finset.erase_ssubset ha)
          (fun x hx => hs x (Finset.mem_of_mem_erase hx))
        have eq := Finset.card_erase_add_one ha
        calc
          _ = s.card * (s.erase a).card.factorial := by
            conv => lhs; rw [← eq, Nat.factorial_succ]
            rw [eq]
          _ ≤ a * ∏ x ∈ s.erase a, x := Nat.mul_le_mul hc he
          _ = _ := Finset.mul_prod_erase s id ha
      · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have localCount (r : ℕ) [NeZero r] (hr : Nat.Prime r) (ho : r ≠ 2) (P : Prop) :
      (Finset.univ.filter (fun x : ZMod r => x ≠ 0 ∧ (P ↔ ¬ IsSquare x))).card = (r-1)/2 := by
    letI : Fact r.Prime := ⟨hr⟩
    let U := (Finset.univ : Finset (ZMod r)).erase 0
    have hu : U.card = r-1 := by simp [U, ZMod.card]
    have mem (x : ZMod r) : x ∈ U ↔ x ≠ 0 := by simp [U]
    have two : (2 : ZMod r) ≠ 0 := by
      have h : 2 < r := lt_of_le_of_ne hr.two_le (Ne.symm ho)
      have hh := ZMod.val_natCast_of_lt h
      norm_num at hh
      intro e
      simp [e] at hh
    have row (x : ZMod r) (hx : x ∈ U) :
        ∑ y ∈ U, (if y*y = x then 1 else 0 : ℕ) = if IsSquare x then 2 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      split
      · next h =>
          obtain ⟨a, rfl⟩ := h
          have ha : a ≠ 0 := by simpa [mem] using hx
          have hn : a ≠ -a := by
            intro e
            exact (mul_ne_zero two ha) (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp e)
          have eq : U.filter (fun y => y*y = a*a) = {a,-a} := by
            ext y
            rw [Finset.mem_filter, mem, ← sq, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact and_iff_right_of_imp (by rintro (rfl|rfl) <;> simp [ha])
          simp [eq, hn]
      · next h =>
          apply Finset.card_eq_zero.mpr
          exact Finset.eq_empty_iff_forall_notMem.mpr fun y hy =>
            h ⟨y, (Finset.mem_filter.mp hy).2.symm⟩
    have count : (U.filter IsSquare).card * 2 = U.card := by
      calc
        _ = ∑ x ∈ U, (if IsSquare x then 2 else 0 : ℕ) := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        _ = ∑ x ∈ U, ∑ y ∈ U, (if y*y = x then 1 else 0 : ℕ) :=
          Finset.sum_congr rfl fun x hx => (row x hx).symm
        _ = ∑ _y ∈ U, 1 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y hy => ?_
          have h := (mem y).mp hy
          simp [mem, h]
        _ = _ := by simp
    have splitU := Finset.card_filter_add_card_filter_not (s := U) IsSquare
    have eq : Finset.univ.filter (fun x : ZMod r => x ≠ 0 ∧ (P ↔ ¬ IsSquare x)) =
        U.filter (fun x => P ↔ ¬ IsSquare x) := by ext; simp [mem]
    rw [eq]
    by_cases h : P
    · simp only [h, true_iff]; omega
    · have e : U.filter (fun x => P ↔ ¬ IsSquare x) = U.filter IsSquare := by
        ext x; simp [h]
      rw [e]; omega
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro m p hp ho hi Q
    letI inst : ∀ i : Fin m, Fact (p i).Prime := fun i => ⟨hp i⟩
    letI nz : NeZero Q := ⟨(Nat.mul_pos (by decide : 0 < 8) (Finset.prod_pos (s := Finset.univ) fun i _ => (hp i).pos)).ne'⟩
    have cop (s : Finset (Fin m)) (i : Fin m) (hi' : i ∉ s) :
        Nat.Coprime (p i) (8 * s.prod p) := by
      apply Nat.Coprime.mul_right
      · change Nat.Coprime (p i) (2^3)
        exact ((Nat.coprime_primes (hp i) Nat.prime_two).mpr (ho i)).pow_right _
      · apply Nat.coprime_prod_right_iff.mpr
        intro j hj
        exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun e => hi' ((hi e).symm ▸ hj))
    have phi (s : Finset (Fin m)) : Nat.totient (8 * s.prod p) =
        4 * ∏ i ∈ s, (p i - 1) := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty, mul_one]; decide
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_left_comm,
          Nat.totient_mul (cop s a ha), Nat.totient_prime (hp a), ih, mul_left_comm]
    refine ⟨phi _, ?_⟩
    intro σ r F z T
    let f : Fin Q → ZMod 8 × ((i : Fin m) → ZMod (p i)) := fun q =>
      ⟨((z * (q.val : ℤ) : ℤ) : ZMod 8), fun i => ((z * (q.val : ℤ) : ℤ) : ZMod (p i))⟩
    have inj : Function.Injective f := by
      intro x y he
      have strip (d : ℕ) (h : ((z * (x.val : ℤ) : ℤ) : ZMod d) =
          ((z * (y.val : ℤ) : ℤ) : ZMod d)) : (d : ℤ) ∣ (x.val : ℤ) - y.val := by
        have hh : (x.val : ZMod d) = (y.val : ZMod d) := by
          cases σ <;> simpa [z] using h
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [sub_eq_zero] using hh
      have hd (s : Finset (Fin m)) : ((8 * s.prod p : ℕ) : ℤ) ∣ (x.val : ℤ) - y.val := by
        induction s using Finset.induction_on with
        | empty => simpa using strip 8 (congrArg Prod.fst he)
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, mul_left_comm, Nat.cast_mul]
          exact (show IsCoprime (p a : ℤ) ((8 * s.prod p : ℕ) : ℤ) from
            (Nat.isCoprime_iff_coprime.mpr (cop s a ha))).mul_dvd
              (strip (p a) (congrFun (congrArg Prod.snd he) a)) ih
      have hq : (x.val : ZMod Q) = (y.val : ZMod Q) := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mpr (hd Finset.univ)
        simpa [sub_eq_zero] using h
      exact Fin.ext (by simpa [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt y.isLt] using congrArg ZMod.val hq)
    have bij : Function.Bijective f := by
      apply (Fintype.bijective_iff_injective_and_card f).mpr
      exact ⟨inj, by simp [Fintype.card_pi, ZMod.card, Q]⟩
    let A (i : Fin m) := Finset.univ.filter (fun x : ZMod (p i) => x ≠ 0 ∧ (i ∈ F ↔ ¬ IsSquare x))
    let B := (i : Fin m) → ↥(A i)
    let a : ZMod 8 := ((2*r.val+1 : ℕ) : ZMod 8)
    have au : IsUnit a := by
      apply (ZMod.isUnit_iff_coprime _ _).mpr
      fin_cases r <;> decide
    have spec (q : Fin Q) : q.val ∈ T ↔ (f q).1 = a ∧ ∀ i, (f q).2 i ∈ A i := by
      have e8 : IsUnit (f q).1 ↔ Nat.Coprime q.val 8 := by
        cases σ <;> simp [f, z, ZMod.isUnit_iff_coprime]
      have ep (i : Fin m) : (f q).2 i ≠ 0 ↔ Nat.Coprime q.val (p i) := by
        have key := (isUnit_iff_ne_zero (a := (q.val : ZMod (p i)))).symm.trans (ZMod.isUnit_iff_coprime q.val (p i))
        cases σ <;> simpa only [f, z, Bool.false_eq_true, if_false, if_true, neg_one_mul, one_mul, Int.cast_neg, Int.cast_natCast, neg_ne_zero] using key
      simp only [T, Finset.mem_filter, Finset.mem_range, q.isLt, true_and, A,
        Finset.mem_univ, ep, Q, Nat.coprime_mul_iff_right, Nat.coprime_prod_right_iff, true_implies]
      change ((_ ∧ _) ∧ (f q).1 = a ∧ _) ↔ _
      exact ⟨fun h => ⟨h.2.1, fun i => ⟨h.1.2 i, h.2.2 i⟩⟩,
        fun h => ⟨⟨e8.mp (h.1.symm ▸ au), fun i => (h.2 i).1⟩, h.1, fun i => (h.2 i).2⟩⟩
    let g : B → Fin Q := fun b => (Equiv.ofBijective f bij).symm (a,fun i => (b i).val)
    have fg (b : B) : f (g b) = (a,fun i => (b i).val) := (Equiv.ofBijective f bij).apply_symm_apply _
    have card : T.card = ∏ i, ((p i - 1)/2) := by
      have eq : T = Finset.univ.image (fun b : B => (g b).val) := by
        ext n
        rw [Finset.mem_image]
        constructor
        · intro hn
          have hlt : n < Q := by
            have ht := hn
            simp only [T, Finset.mem_filter, Finset.mem_range] at ht
            exact ht.1
          let q : Fin Q := ⟨n, hlt⟩
          obtain ⟨h1,h2⟩ := (spec q).mp hn
          let b : B := fun i => ⟨_, h2 i⟩
          have e : g b = q := inj ((fg b).trans (Prod.ext h1.symm rfl))
          exact ⟨b, Finset.mem_univ _, congrArg Fin.val e⟩
        · rintro ⟨b,_,rfl⟩
          apply (spec _).mpr
          rw [fg]
          exact ⟨rfl,fun i => (b i).property⟩
      rw [eq, Finset.card_image_of_injective, Finset.card_univ]
      · unfold B
        rw [Fintype.card_pi]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Fintype.card_coe]
        convert localCount _ (hp i) (ho i) (i ∈ F) using 2
        ext x; simp [A]
      · intro b c h
        have he := congrArg f (show g b = g c from Fin.ext h)
        rw [fg, fg] at he
        exact funext fun i => Subtype.ext (congrFun (congrArg Prod.snd he) i)
    refine ⟨card, ?_⟩
    have eq : Nat.totient Q = 4 * 2^m * T.card := by
      rw [card, phi, mul_assoc]
      congr 1
      have h (i : Fin m) : p i - 1 = 2 * ((p i - 1)/2) := by
        have := (hp i).odd_of_ne_two (ho i)
        obtain ⟨k,hk⟩ := this
        omega
      simp_rw [show (fun i => p i - 1) = (fun i => 2 * ((p i - 1)/2)) from funext h]
      rw [Finset.prod_mul_distrib]; simp
    have pos : 0 < Q := Nat.mul_pos (by decide) (Finset.prod_pos fun i _ => (hp i).pos)
    have ht := Nat.totient_pos.mpr pos
    rw [eq] at ht ⊢
    have tc : 0 < T.card := Nat.pos_of_mul_pos_left ht
    push_cast
    have tpos : 0 < (T.card : ℝ) := by exact_mod_cast tc
    rw [div_eq_div_iff (mul_ne_zero (by positivity) tpos.ne') (by positivity)]
    ring
  · intro m N p hp _ _ hn hd Q c d
    let L (S : Finset (Fin m)) := ∑ i ∈ S, Real.log (p i : ℝ)
    have pp (S : Finset (Fin m)) : 0 < ((S.prod p : ℕ) : ℝ) := by
      exact_mod_cast (Finset.prod_pos (s := S) fun i _ => (hp i).pos)
    have lp (S : Finset (Fin m)) : Real.log ((S.prod p : ℕ) : ℝ) = L S := by
      unfold L
      rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hp i).ne_zero)]
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      convert Real.log_pow (2 : ℝ) 3 using 1 <;> norm_num
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      convert Real.log_pow (2 : ℝ) 2 using 1 <;> norm_num
    have avg : 2 * ∑ S : Finset (Fin m), L S = 2^m * L Finset.univ := by
      have h : ∑ S : Finset (Fin m), L Sᶜ = ∑ S : Finset (Fin m), L S :=
        Equiv.sum_comp (show Equiv.Perm (Finset (Fin m)) from ⟨fun S => Sᶜ, fun S => Sᶜ, compl_compl, compl_compl⟩) L
      rw [two_mul]
      conv => lhs; rhs; rw [← h]
      rw [← Finset.sum_add_distrib]
      have hh (S : Finset (Fin m)) : L S + L Sᶜ = L Finset.univ := Finset.sum_add_sum_compl S _
      simp_rw [hh]
      simp [Fintype.card_finset]
    have split (b e : Bool) (S : Finset (Fin m)) : Real.log (d b e S : ℝ) = Real.log (c b e : ℝ) + L S := by
      have hc : (c b e : ℝ) ≠ 0 := by cases b <;> cases e <;> norm_num [c]
      unfold d
      rw [Nat.cast_mul, Real.log_mul hc (pp S).ne', lp]
    refine ⟨?_, ?_, ?_⟩
    · rw [div_eq_iff (by positivity), Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, split, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
      norm_num [c, h8, h4]
      unfold L at *
      linarith only [avg]
    · have hh : 0 ≤ L Finset.univ := Finset.sum_nonneg fun i _ =>
        Real.log_nonneg (by exact_mod_cast (hp i).one_lt.le)
      unfold Q
      rw [Nat.cast_mul, Real.log_mul (by norm_num : (8 : ℕ) ≠ (0:ℝ)) (pp Finset.univ).ne', lp]
      norm_num [h8]
      unfold L at *
      linarith
    · apply Real.log_le_log
      · unfold Q; rw [Nat.cast_mul]; have := pp Finset.univ; positivity
      · unfold Q; rw [Nat.cast_mul, Nat.cast_ofNat]; exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_dvd hn hd)) (by norm_num)
  · intro X hx
    have x : (2 : ℝ) ≤ X := by exact_mod_cast hx
    let f : ℝ → ℝ := fun u => 1 / Real.log u
    have integ (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) : IntervalIntegrable f MeasureTheory.volume a b := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hab]
      intro u hu
      have h : 1 < u := by linarith [hu.1]
      exact continuousWithinAt_const.div (Real.continuousAt_log (by linarith : u ≠ 0)).continuousWithinAt (Real.log_pos h).ne'
    have xx : (X : ℝ) ≤ 2*X := by linarith
    have i := integ X (2*X) x xx
    have e := intervalIntegral.integral_add_adjacent_intervals (integ 2 X le_rfl x) i
    change (X : ℝ) ≤ ((∫ u in (2 : ℝ)..2*X, f u) - (∫ u in (2 : ℝ)..X, f u)) * _
    rw [← e, add_sub_cancel_left, ← div_le_iff₀ (Real.log_pos (by linarith : (1 : ℝ) < 2*X))]
    have h := intervalIntegral.integral_mono_on xx (intervalIntegrable_const (c := f (2*X))) i
      (fun u hu => one_div_le_one_div_of_le (Real.log_pos (by linarith [hu.1] : 1 < u))
        (Real.log_le_log (by linarith [hu.1]) hu.2))
    rw [intervalIntegral.integral_const, smul_eq_mul, show 2*(X : ℝ)-X = X by ring] at h
    simpa [f, div_eq_mul_inv] using h
  · intro m N X hn hx h
    have n : (1 : ℝ) ≤ N := by exact_mod_cast hn
    have x : (2 : ℝ) ≤ X := by exact_mod_cast hx
    let B := Real.log (2*N*X)
    have b : 1 ≤ B := by
      have hh : (2 : ℝ)^2 ≤ 2*N*X := by nlinarith
      have hl := Real.log_le_log (by norm_num) hh
      rw [Real.log_pow] at hl
      norm_num at hl
      unfold B; linarith
    have big : 576 ≤ (X : ℝ) := by
      have h1 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := m)
      have h2 := one_le_pow₀ b (n := 4)
      have h3 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ B^4)
      change 576 * 4^m * B^4 ≤ (X : ℝ) at h
      linarith
    have lx : 6 ≤ Real.log X := by
      have hh := Real.log_le_log (by norm_num : (0:ℝ) < 2^9) (by linarith only [big] : (2:ℝ)^9 ≤ X)
      rw [Real.log_pow] at hh
      norm_num at hh; linarith
    have ln : Real.log (8*N) ≤ B := Real.log_le_log (by positivity) (by nlinarith)
    refine ⟨lx,ln,?_⟩
    intro t ht
    have lo : (X : ℝ) ≤ t := by rcases ht with rfl|rfl <;> linarith
    have up : t ≤ 2*N*X := by rcases ht with rfl|rfl <;> nlinarith
    have lt := lx.trans (Real.log_le_log (by linarith) lo)
    have tu : Real.log t ≤ B := Real.log_le_log (by linarith) up
    have pi := Real.pi_gt_three
    have a : 1/(2*Real.pi) + 3/Real.log t ≤ 2/3 := by
      have a1 : 1/(2*Real.pi) ≤ 1/6 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      have a2 : 3/Real.log t ≤ 1/2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      linarith
    have a3 : Real.log t/(8*Real.pi) ≤ B/24 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
    have a4 : 1/(4*Real.pi) ≤ 1/12 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have a5 : 6/Real.log t ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have a6 := mul_le_mul a ln (Real.log_nonneg (by linarith)) (by norm_num)
    change _ ≤ B
    linarith
  · intro m N p hp _ hi hn hd
    have hf : m.factorial ≤ N := by
      have h := factBound (Finset.univ.image p) (by
        intro x hx
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
        exact (hp i).pos)
      rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin,
        Finset.prod_image hi.injOn] at h
      exact h.trans (Nat.le_of_dvd hn hd)
    refine ⟨hf, ?_⟩
    exact gmThreshold m N hn hf
