import Mathlib
open Finset
noncomputable section
private def fe (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x:ℂ))
private theorem fe_add (x y : ℝ) : fe (x+y)=fe x*fe y := by
  unfold fe; push_cast; rw [mul_add,Complex.exp_add]
private theorem fe_zero : fe 0=1 := by simp [fe]
private theorem fe_norm (x : ℝ) : ‖fe x‖=1 := by
  unfold fe; rw [Complex.norm_exp]; simp [Complex.mul_re,Complex.mul_im]
private theorem fe_conj (x : ℝ) : star (fe x)=fe (-x) := by
  change (starRingEnd ℂ) (fe x)=_
  unfold fe
  rw [← Complex.exp_conj]
  congr 1
  push_cast
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I, map_ofNat]
  ring
private theorem fe_orthog (q : ℕ) (hq : q≠0) (a : ℤ) :
    (∑ j : Fin q, fe ((a:ℝ)*(j.val:ℝ)/q)) =
      if (q:ℤ) ∣ a then (q:ℂ) else 0 := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (q:ℂ))
  have hζ : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hq
  have hqC : (q:ℂ)≠0 := by exact_mod_cast hq
  have H (j : ℕ) : fe ((a:ℝ)*(j:ℝ)/q)=(ζ^a)^j := by
    unfold fe ζ
    rw [←Complex.exp_int_mul,←Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => fe ((a:ℝ)*(j:ℝ)/q)) q]
  simp_rw [H]
  by_cases h : (q:ℤ)∣a
  · rw [(hζ.zpow_eq_one_iff_dvd a).mpr h]
    simp [h]
  · have hn : ζ^a ≠ 1 := fun he => h ((hζ.zpow_eq_one_iff_dvd a).mp he)
    have hp : (ζ^a)^q=1 := by
      rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,hζ.pow_eq_one,one_zpow]
    rw [geom_sum_eq hn,hp,ite_eq_right h]
    simp
private def fw (N m : ℕ) :=
    ((range (2*N) ×ˢ range (2*N)).filter (fun p : ℕ×ℕ => p.1+p.2=m)).card
private def fpoly (N : ℕ) (y : ℝ) : ℂ :=
    ∑ m ∈ range (4*N), (fw N m:ℂ)*fe ((m:ℝ)*y)
private theorem fpoly_sq (N : ℕ) (y : ℝ) :
    fpoly N y = (∑ a ∈ range (2*N), fe ((a:ℝ)*y))^2 := by
  unfold fpoly
  rw [pow_two,sum_mul]
  simp_rw [mul_sum,←fe_add]
  have h : (∑ m ∈ range (4*N), ∑ p ∈ range (2*N) ×ˢ range (2*N) with p.1+p.2=m, fe (((p.1:ℝ)+(p.2:ℝ))*y)) =
      ∑ p ∈ range (2*N) ×ˢ range (2*N), fe (((p.1:ℝ)+(p.2:ℝ))*y) := by
    apply sum_fiberwise_of_maps_to (g := fun p:ℕ×ℕ => p.1+p.2)
    intro p hp
    obtain ⟨h1,h2⟩:=mem_product.mp hp
    exact mem_range.mpr (by have := mem_range.mp h1; have := mem_range.mp h2; omega)
  calc
    _ = ∑ m ∈ range (4*N), ∑ p ∈ range (2*N) ×ˢ range (2*N) with p.1+p.2=m, fe (((p.1:ℝ)+(p.2:ℝ))*y) := by
      apply sum_congr rfl
      intro m hm
      calc
        _ = ∑ p ∈ (range (2*N) ×ˢ range (2*N)).filter (fun p:ℕ×ℕ=>p.1+p.2=m), fe ((m:ℝ)*y) := by rw [sum_const,nsmul_eq_mul]; rfl
        _ = _ := by
          apply sum_congr rfl
          intro p hp
          have H := (mem_filter.mp hp).2
          rw [←Nat.cast_add,H]
    _ = _ := h
    _ = _ := by rw [sum_product]; simp_rw [add_mul]
private theorem fpoly_avg (N P : ℕ) (hP : 4*N<P) (β : ℝ) :
    (1/(P:ℝ))*∑ j:Fin P, ‖fpoly N ((j.val:ℝ)/P+β)‖=(2*N:ℝ) := by
  have hp0 : P≠0 := by omega
  have hpR : (P:ℝ)≠0 := by exact_mod_cast hp0
  let Z (j : Fin P) := ∑ a ∈ range (2*N),fe ((a:ℝ)*((j.val:ℝ)/P+β))
  have hZ (j : Fin P) : ((‖fpoly N ((j.val:ℝ)/P+β)‖:ℝ):ℂ) = Z j*star (Z j) := by
    rw [fpoly_sq,norm_pow]
    change ((‖Z j‖^2:ℝ):ℂ)=_
    rw [show star (Z j)= (starRingEnd ℂ) (Z j) by rfl,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hcalc : (∑ j:Fin P, Z j*star (Z j))=(P:ℂ)*(2*N:ℝ) := by
    unfold Z
    simp_rw [star_sum,fe_conj,sum_mul,mul_sum,←fe_add]
    have hpt (a b : ℕ) (j : Fin P) : fe ((a:ℝ)*((j.val:ℝ)/P+β) + -((b:ℝ)*((j.val:ℝ)/P+β))) =
        fe (((a:ℤ)-(b:ℤ):ℤ)*(j.val:ℝ)/P)*fe (((a:ℝ)-(b:ℝ))*β) := by
      rw [←fe_add]; congr 1;push_cast;ring
    simp_rw [hpt]
    rw [sum_comm]
    apply Eq.trans (sum_congr rfl (fun a _=> sum_comm))
    calc
      _ = ∑ a ∈ range (2*N), ∑ b ∈ range (2*N), (∑ j:Fin P,fe (((a:ℤ)-(b:ℤ):ℤ)*(j.val:ℝ)/P))*fe (((a:ℝ)-(b:ℝ))*β) := by simp_rw [sum_mul]
      _ = ∑ a ∈ range (2*N), ∑ b ∈ range (2*N), if a=b then (P:ℂ) else 0 := by
        apply sum_congr rfl
        intro a ha
        apply sum_congr rfl
        intro b hb
        rw [fe_orthog P hp0]
        have H : (P:ℤ)∣((a:ℤ)-b) ↔ a=b := by
          constructor
          · rintro ⟨k,hk⟩
            have H1 : |(a:ℤ)-b| < P := by
              have ha' := mem_range.mp ha
              have hb' := mem_range.mp hb
              rw [abs_lt]
              omega
            rw [hk,abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤P)] at H1
            have hk0 : k=0 := by
              by_contra hne
              have hka : 0 < |k| := abs_pos.mpr hne
              have H' : (P:ℤ)≤(P:ℤ)*|k| := by nlinarith
              omega
            rw [hk0,mul_zero] at hk
            omega
          · intro h;subst b;simp
        by_cases h : a=b
        · subst b; simp [fe_zero]
        · simp [show ¬(P:ℤ)∣((a:ℤ)-b) from fun hd=>h (H.mp hd),h]
      _ = ∑ a ∈ range (2*N),(P:ℂ) := by
        apply sum_congr rfl
        intro a ha
        simp [ha]
      _ = _ := by simp;ring
  have H : ((∑ j:Fin P, ‖fpoly N ((j.val:ℝ)/P+β)‖):ℂ)=(P:ℂ)*(2*N:ℝ) := by
    push_cast
    simp_rw [hZ]
    simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast] using hcalc
  have Hreal := congrArg Complex.re H
  simp [Complex.mul_re] at Hreal
  rw [Hreal]
  field_simp
private def fproj (N P q : ℕ) (j : Fin P) : ℂ :=
    ∑ m ∈ (range (4*N)).filter (fun m => q∣m), (fw N m:ℂ)*fe ((m:ℝ)*(j.val:ℝ)/P)
private theorem fproj_eq (N P q : ℕ) (hq : q≠0) (j : Fin P) :
    fproj N P q j=(1/(q:ℂ))*∑ l:Fin q, fpoly N ((j.val:ℝ)/P+(l.val:ℝ)/q) := by
  unfold fproj fpoly
  simp_rw [mul_sum]
  rw [sum_comm,sum_filter]
  apply sum_congr rfl
  intro m hm
  have H (l : Fin q) : (fw N m:ℂ)*fe ((m:ℝ)*((j.val:ℝ)/P+(l.val:ℝ)/q)) =
      ((fw N m:ℂ)*fe ((m:ℝ)*(j.val:ℝ)/P))*fe ((m:ℝ)*(l.val:ℝ)/q) := by
    rw [mul_add,fe_add,←mul_div_assoc,←mul_div_assoc,mul_assoc]
  simp_rw [H]
  simp_rw [←mul_assoc]
  rw [← mul_sum,show (∑ l:Fin q,fe ((m:ℝ)*(l.val:ℝ)/q)) = if q∣m then (q:ℂ) else 0 by
    simpa [Int.natCast_dvd] using fe_orthog q hq (m:ℤ)]
  by_cases hd : q∣m
  · simp only [hd,ite_true];field_simp
  · simp [hd]
private theorem fproj_avg (N P q : ℕ) (hP : 4*N<P) (hq : q≠0) :
    (1/(P:ℝ))*∑ j:Fin P,‖fproj N P q j‖≤(2*N:ℝ) := by
  have hqR : (q:ℝ)≠0 := by exact_mod_cast hq
  have hpR : (P:ℝ)≠0 := by exact_mod_cast (show P≠0 by omega)
  have h (j : Fin P) : ‖fproj N P q j‖ ≤ (1/(q:ℝ))*∑ l:Fin q,‖fpoly N ((j.val:ℝ)/P+(l.val:ℝ)/q)‖ := by
    rw [fproj_eq N P q hq,norm_mul]
    have H : ‖(1/(q:ℂ))‖=(1/(q:ℝ)) := by simp
    rw [H]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  calc
    _ ≤ (1/(P:ℝ))*∑ j:Fin P,(1/(q:ℝ))*∑ l:Fin q,‖fpoly N ((j.val:ℝ)/P+(l.val:ℝ)/q)‖ :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun j _=>h j)) (by positivity)
    _ = (1/(q:ℝ))*∑ l:Fin q,(1/(P:ℝ))*∑ j:Fin P,‖fpoly N ((j.val:ℝ)/P+(l.val:ℝ)/q)‖ := by
      simp_rw [←mul_sum]
      rw [sum_comm (s:=univ) (t:=univ)]
      ring
    _ = _ := by simp_rw [fpoly_avg N P hP];simp;field_simp

theorem Conjectures.Goldbach.RoughFejerTruncatedSingularNormBound : (by
  classical
  exact
    ∀ (N D P : ℕ), 1 ≤ N → 1 ≤ D → 4 * N < P → ∀ (C2 : ℝ), 0 < C2 →
      let w0 : ℕ → ℕ := fun m =>
        ((Finset.range (2 * N) ×ˢ Finset.range (2 * N)).filter (fun p => p.1 + p.2 = m)).card
      let g : ℕ → ℝ := fun d =>
        if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors, ((p : ℝ) - 2)⁻¹ else 0
      let rD : ℕ → ℝ := fun m =>
        if Even m then
          (w0 m : ℝ) * (2 * C2) * ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ m), g d
        else 0
      let e : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))
      let M2 : Fin P → ℂ := fun j =>
        ∑ m ∈ Finset.range (4 * N), (rD m : ℂ) * e ((m : ℝ) * (j.1 : ℝ) / (P : ℝ))
      ((∀ m : ℕ, Odd m → rD m = 0) ∧
       (∀ m : ℕ, Even m → 2 * C2 * (w0 m : ℝ) ≤ rD m) ∧
       (∀ s : ℕ, 1 ≤ s → s ≤ N → N ≤ w0 (2 * N - s))) ∧
      (∀ β : ℝ,
        (1 / (P : ℝ)) *
          ∑ j : Fin P,
            ‖∑ m ∈ Finset.range (4 * N),
              (w0 m : ℂ) * e ((m : ℝ) * ((j.1 : ℝ) / (P : ℝ) + β))‖ =
          (2 * N : ℝ)) ∧
      ((1 / (P : ℝ)) * ∑ j : Fin P, ‖M2 j‖ ≤
        4 * C2 * (N : ℝ) * ∑ d ∈ Finset.Icc 1 D, g d)) := by
  classical
  intro N D P hN hD hP C2 hC
  dsimp only
  let g (d : ℕ) : ℝ := if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors, ((p:ℝ)-2)⁻¹ else 0
  let rD (m : ℕ) := if Even m then (fw N m:ℝ)*(2*C2)*∑ d ∈ (Icc 1 D).filter (fun d => d∣m),g d else 0
  have hg (d : ℕ) : 0≤g d := by
    unfold g
    split_ifs with H
    · apply prod_nonneg
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have h2 : 2 < p := by
        have hpd := Nat.dvd_of_mem_primeFactors hp
        rcases hpr.eq_two_or_odd with he|ho
        · subst p
          have he := Nat.dvd_iff_mod_eq_zero.mp hpd
          have hh := Nat.odd_iff.mp H.1
          omega
        · have hh:=hpr.two_le
          omega
      exact inv_nonneg.mpr (by exact_mod_cast (show 0≤(p:ℤ)-2 by omega))
    · exact le_rfl
  change ((∀ m, Odd m → rD m = 0) ∧ (∀ m, Even m → 2*C2*(fw N m:ℝ) ≤ rD m) ∧ _) ∧ (∀ β, (1/(P:ℝ))*∑ j:Fin P,‖fpoly N ((j.val:ℝ)/P+β)‖=2*N) ∧ _
  refine ⟨⟨?_,?_,?_⟩,fpoly_avg N P hP,?_⟩
  · intro m hm
    simp [rD,Nat.not_even_iff_odd.mpr hm]
  · intro m hm
    have h1 : 1∈(Icc 1 D).filter (fun d => d∣m) := by simp [hD]
    have H := single_le_sum (f:=g) (fun i _ => hg i) h1
    have hG : g 1=1 := by simp [g]
    rw [hG] at H
    rw [show rD m = (fw N m:ℝ)*(2*C2)*∑ d ∈ (Icc 1 D).filter (fun d=>d∣m),g d by simp [rD,hm]]
    nlinarith [mul_le_mul_of_nonneg_left H (show 0≤(fw N m:ℝ)*(2*C2) by positivity)]
  · intro s hs hsn
    let q := 2*N-s
    let f (a : ℕ) := (a,q-a)
    have hcard : ((range N).image f).card=N := by rw [card_image_of_injective _ (fun a b h => congrArg Prod.fst h),card_range]
    have hsub : (range N).image f ⊆ (range (2*N) ×ˢ range (2*N)).filter (fun p:ℕ×ℕ=>p.1+p.2=q) := by
      intro p hp
      obtain ⟨a,ha,rfl⟩:=mem_image.mp hp
      have Ha:=mem_range.mp ha
      have hq : N≤q ∧ q<2*N := by dsimp [q];omega
      apply mem_filter.mpr
      dsimp [f]
      exact ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,by omega⟩
    have H:=card_le_card hsub
    rwa [hcard] at H
  · let M2 (j : Fin P) := ∑ m ∈ range (4*N), (rD m:ℂ)*fe ((m:ℝ)*(j.val:ℝ)/P)
    have hm (j : Fin P) : M2 j=(2*C2:ℝ)*∑ d∈Icc 1 D,(g d:ℂ)*fproj N P (Nat.lcm 2 d) j := by
      unfold M2 fproj
      have H (m : ℕ) : (rD m:ℂ) = ((2*C2:ℝ):ℂ)* (fw N m:ℂ) * ∑ d ∈ Icc 1 D, if Nat.lcm 2 d∣m then (g d:ℂ) else 0 := by
        unfold rD
        by_cases h : Even m
        · simp only [h,ite_true,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat,Complex.ofReal_sum,sum_filter]
          have H (d : ℕ) : Nat.lcm 2 d∣m ↔ d∣m := ⟨fun hd=> (Nat.dvd_lcm_right 2 d).trans hd,fun hd=>Nat.lcm_dvd (even_iff_two_dvd.mp h) hd⟩
          simp_rw [H]
          rw [mul_comm (fw N m:ℂ)]
          congr 1
          apply sum_congr rfl
          intro d hd
          by_cases he : d∣m <;> simp [he]
        · simp only [h,ite_false,Complex.ofReal_zero]
          have H (d : ℕ) : ¬Nat.lcm 2 d∣m := fun hd=>h (even_iff_two_dvd.mpr ((Nat.dvd_lcm_left 2 d).trans hd))
          simp [H]
      simp_rw [H,sum_filter]
      simp_rw [mul_sum,sum_mul,mul_assoc]
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro m hm
      by_cases hdv : Nat.lcm 2 d ∣ m
      · simp only [hdv,ite_true,Complex.ofReal_mul,Complex.ofReal_ofNat]; ring
      · simp [hdv]
    have hBound (j : Fin P) : ‖M2 j‖≤2*C2*∑ d∈Icc 1 D,g d*‖fproj N P (Nat.lcm 2 d) j‖ := by
      rw [hm,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤2*C2)]
      apply mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by positivity)
      apply sum_congr rfl
      intro d hd
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hg d)]
    calc
      _ ≤ (1/(P:ℝ))*∑ j:Fin P,2*C2*∑ d∈Icc 1 D,g d*‖fproj N P (Nat.lcm 2 d) j‖ := mul_le_mul_of_nonneg_left (sum_le_sum fun j _=>hBound j) (by positivity)
      _ = 2*C2*∑ d∈Icc 1 D,g d*((1/(P:ℝ))*∑ j:Fin P,‖fproj N P (Nat.lcm 2 d) j‖) := by
        simp_rw [mul_sum,mul_assoc]
        rw [sum_comm]
        apply sum_congr rfl
        intro d hd
        apply sum_congr rfl
        intro j hj
        ring
      _ ≤ 2*C2*∑ d∈Icc 1 D,g d*(2*N) := by
        apply mul_le_mul_of_nonneg_left (sum_le_sum fun d hd=>mul_le_mul_of_nonneg_left (fproj_avg N P _ hP (by have := (mem_Icc.mp hd).1; positivity)) (hg d)) (by positivity)
      _ = _ := by rw [←sum_mul];ring
