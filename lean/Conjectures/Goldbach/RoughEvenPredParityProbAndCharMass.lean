import Mathlib
open Finset
theorem char_unit_norm_local {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (u:(ZMod q)ˣ) :
    ‖χ (u:ZMod q)‖=1 := by
  have hpow : (χ (u:ZMod q)) ^ Fintype.card (ZMod q)ˣ=1 := by
    rw [←map_pow,←Units.val_pow_eq_pow_val,pow_card_eq_one,Units.val_one,map_one]
  have H : ‖χ (u:ZMod q)‖ ^ Fintype.card (ZMod q)ˣ=1 := by rw [←norm_pow,hpow,norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp H

theorem char_unit_kernel_local {q:ℕ} [NeZero q] (u v:(ZMod q)ˣ) :
    (∑ χ:DirichletCharacter ℂ q,χ (u:ZMod q)*star (χ (v:ZMod q)))=
      if u=v then (q.totient:ℂ) else 0 := by
  classical
  have hstar (χ:DirichletCharacter ℂ q) : star (χ (v:ZMod q))=χ (v:ZMod q)⁻¹ := by
    have hnorm:=char_unit_norm_local χ v
    have A : χ (v:ZMod q)*star (χ (v:ZMod q))=1 := by
      change χ (v:ZMod q)*starRingEnd ℂ (χ (v:ZMod q))=1
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hnorm]
      norm_num
    have B : χ (v:ZMod q)*χ (v:ZMod q)⁻¹=1 := by rw [←map_mul,ZMod.mul_inv_of_unit _ v.isUnit,map_one]
    have H : χ (v:ZMod q)≠0 := by intro H;rw [H,zero_mul] at B;exact zero_ne_one B
    exact mul_left_cancel₀ H (A.trans B.symm)
  calc
    _=∑ χ:DirichletCharacter ℂ q,χ (v:ZMod q)⁻¹*χ (u:ZMod q):=sum_congr rfl (fun χ _=>by rw [hstar];ring)
    _=if (v:ZMod q)=(u:ZMod q) then (q.totient:ℂ) else 0:=DirichletCharacter.sum_char_inv_mul_char_eq ℂ v.isUnit u
    _=_:=by simp [Units.val_inj,eq_comm]

theorem normalized_char_kernel {q:ℕ} [NeZero q] (u v:(ZMod q)ˣ) :
    (1/(q.totient:ℂ))*(∑ χ:DirichletCharacter ℂ q,χ (u:ZMod q)*star (χ (v:ZMod q)))=
      if u=v then 1 else 0 := by
  classical
  have ht : (q.totient:ℂ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  rw [char_unit_kernel_local]
  split_ifs <;> simp [ht]

theorem char_bilinear_local {q:ℕ} [NeZero q] (a b:(ZMod q)ˣ→ℂ) :
    (∑ u:(ZMod q)ˣ,a u*b u)=(1/(q.totient:ℂ))*∑ χ:DirichletCharacter ℂ q,
      (∑ u:(ZMod q)ˣ,a u*χ (u:ZMod q))*(∑ v:(ZMod q)ˣ,b v*star (χ (v:ZMod q))) := by
  classical
  calc
    _=∑ u:(ZMod q)ˣ,∑ v:(ZMod q)ˣ,a u*b v*(if u=v then 1 else 0):=by
      apply sum_congr rfl
      intro u _
      simp [mul_ite]
    _=∑ u:(ZMod q)ˣ,∑ v:(ZMod q)ˣ,a u*b v*((1/(q.totient:ℂ))*(∑ χ:DirichletCharacter ℂ q,χ (u:ZMod q)*star (χ (v:ZMod q)))):=by
      simp_rw [normalized_char_kernel]
    _=∑ u:(ZMod q)ˣ,∑ v:(ZMod q)ˣ,∑ χ:DirichletCharacter ℂ q,
        (1/(q.totient:ℂ))*(a u*χ (u:ZMod q))*(b v*star (χ (v:ZMod q))) := by
      apply sum_congr rfl;intro u _
      apply sum_congr rfl;intro v _
      simp_rw [mul_sum]
      apply sum_congr rfl;intro χ _
      ring
    _=∑ u:(ZMod q)ˣ,∑ χ:DirichletCharacter ℂ q,∑ v:(ZMod q)ˣ,
        (1/(q.totient:ℂ))*(a u*χ (u:ZMod q))*(b v*star (χ (v:ZMod q))) := sum_congr rfl (fun u _=>sum_comm)
    _=∑ χ:DirichletCharacter ℂ q,∑ u:(ZMod q)ˣ,∑ v:(ZMod q)ˣ,
        (1/(q.totient:ℂ))*(a u*χ (u:ZMod q))*(b v*star (χ (v:ZMod q))) := sum_comm
    _=_:=by
      rw [mul_sum]
      apply sum_congr rfl;intro χ _
      rw [sum_mul,mul_sum]
      apply sum_congr rfl;intro u _
      rw [←mul_sum,mul_assoc]
theorem Conjectures.Goldbach.RoughEvenPredParityProbAndCharMass : (by
  classical
  exact
    (∀ (G : ℕ) (δ₀ : ℝ) (p : Fin G → ℝ),
      1 ≤ G → 0 ≤ δ₀ → δ₀ ≤ 1 / 2 → (∀ i : Fin G, δ₀ ≤ p i ∧ p i ≤ 1 - δ₀) →
      let weight : (Fin G → Bool) → ℝ := fun s => ∏ i : Fin G, if s i then p i else 1 - p i
      let P1 : ℝ := ∑ s ∈ Finset.univ.filter (fun s : Fin G → Bool =>
        (Finset.univ.filter (fun i : Fin G => s i = true)).card % 2 = 1), weight s
      let P0 : ℝ := ∑ s ∈ Finset.univ.filter (fun s : Fin G → Bool =>
        (Finset.univ.filter (fun i : Fin G => s i = true)).card % 2 = 0), weight s
      (δ₀ ≤ P1 ∧ P1 ≤ 1 - δ₀) ∧ (δ₀ ≤ P0 ∧ P0 ≤ 1 - δ₀)) ∧
    (∀ (S : Finset ℕ) (w : ℕ → ℝ) (δ T : ℝ),
      (∀ r ∈ S, 1 ≤ r) → (∀ r ∈ S, 0 ≤ w r) → 0 < δ → 0 < T →
      (∑ r ∈ S.filter (fun r : ℕ => T < (r : ℝ)), w r / (r : ℝ)) ≤
        T ^ (-δ) * ∑ r ∈ S, w r * (r : ℝ) ^ (-1 + δ)) ∧
    (∀ (q : ℕ) [NeZero q],
      (∀ u v : (ZMod q)ˣ,
        ((1 : ℂ) / (Nat.totient q : ℂ)) *
          (∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q) * star (χ (v : ZMod q))) =
          if u = v then 1 else 0) ∧
      (∀ a b : (ZMod q)ˣ → ℂ,
        (∑ u : (ZMod q)ˣ, a u * b u) =
          ((1 : ℂ) / (Nat.totient q : ℂ)) *
            ∑ χ : DirichletCharacter ℂ q,
              (∑ u : (ZMod q)ˣ, a u * χ (u : ZMod q)) *
                (∑ v : (ZMod q)ˣ, b v * star (χ (v : ZMod q))))) ∧
    (∀ (q : ℕ) [NeZero q],
      (∀ u v : (ZMod q)ˣ,
        (∑ χ : DirichletCharacter ℂ q, ‖χ (u : ZMod q)‖ * ‖χ (v : ZMod q)‖ / (Nat.totient q : ℝ)) = 1) ∧
      (∀ a b : (ZMod q)ˣ → ℂ,
        ‖∑ u : (ZMod q)ˣ, a u * b u‖ ≤
          ((1 : ℝ) / (Nat.totient q : ℝ)) *
            ∑ χ : DirichletCharacter ℂ q,
              ‖∑ u : (ZMod q)ˣ, a u * χ (u : ZMod q)‖ *
                ‖∑ v : (ZMod q)ˣ, b v * star (χ (v : ZMod q))‖))) := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro G δ p hG hδ hδ2 hp
    dsimp only
    let W (s:Fin G→Bool):ℝ:=∏ i:Fin G,if s i then p i else 1-p i
    let c (s:Fin G→Bool):ℕ:=(univ.filter (fun i:Fin G=>s i=true)).card
    let P0 := ∑ s∈univ.filter (fun s:Fin G→Bool=>c s % 2=0),W s
    let P1 := ∑ s∈univ.filter (fun s:Fin G→Bool=>c s % 2=1),W s
    have hsum : (∑ s:Fin G→Bool,W s)=1 := by
      have H:=Fintype.prod_sum (fun (i:Fin G) (b:Bool)=>if b then p i else 1-p i)
      change (∏ i:Fin G,∑ b:Bool,if b then p i else 1-p i)=(∑ s:Fin G→Bool,W s) at H
      rw [←H];simp
    have Hpar (s:Fin G→Bool) : c s % 2=0 ∨ c s % 2=1 := by omega
    have H01 : P0+P1=1 := by
      dsimp [P0,P1]
      rw [←hsum,sum_filter,sum_filter,←sum_add_distrib]
      apply sum_congr rfl
      intro s _
      rcases Hpar s with H|H <;> simp [H]
    let v (i:Fin G) (s:Bool):ℝ:=if s then -p i else 1-p i
    have E (s:Fin G→Bool) : (∏ i:Fin G,v i (s i))=(-1:ℝ)^(c s)*W s := by
      have H (i:Fin G) : v i (s i)=(if s i then (-1:ℝ) else 1)*(if s i then p i else 1-p i) := by cases s i <;> simp [v]
      simp_rw [H,prod_mul_distrib]
      rw [prod_ite]
      simp [c,W]
    have Hdiff : P0-P1=∏ i:Fin G,(1-2*p i) := by
      have Hsum : (∑ s:Fin G→Bool,(-1:ℝ)^(c s)*W s)=∏ i:Fin G,(1-2*p i) := by
        simp_rw [←E]
        rw [←Fintype.prod_sum]
        apply prod_congr rfl
        intro i _
        simp [v]
        ring
      rw [←Hsum]
      dsimp [P0,P1]
      rw [sum_filter,sum_filter,←sum_sub_distrib]
      apply sum_congr rfl
      intro s _
      rcases Hpar s with H|H
      · have H1 : Even (c s) := Nat.even_iff.mpr H
        simp [H,H1.neg_one_pow]
      · have H1 : Odd (c s) := Nat.odd_iff.mpr H
        simp [H,H1.neg_one_pow]
    have hbound (i:Fin G) : |1-2*p i|≤1-2*δ := abs_le.mpr ⟨by linarith [(hp i).2],by linarith [(hp i).1]⟩
    have hprod : |P0-P1|≤1-2*δ := by
      rw [Hdiff,Finset.abs_prod]
      let j:Fin G:=⟨0,by omega⟩
      have H : ∏ i:Fin G,|1-2*p i|≤∏ i:Fin G,if i=j then 1-2*δ else 1 := by
        apply prod_le_prod₀ (fun i _=>abs_nonneg _)
        intro i _
        by_cases Q:i=j
        · subst i;simpa using hbound j
        · simp [Q];linarith [hbound i]
      simpa [prod_ite] using H
    obtain ⟨Hlo,Hhi⟩:=abs_le.mp hprod
    change (δ≤P1 ∧ P1≤1-δ)∧(δ≤P0 ∧ P0≤1-δ)
    constructor <;> constructor <;> linarith
  · intro S w δ T hS hw hδ hT
    rw [mul_sum]
    have Hsum : (∑ r∈S.filter (fun r:ℕ=>T<(r:ℝ)), T^(-δ)*(w r*(r:ℝ)^(-1+δ))) ≤ ∑ r∈S,T^(-δ)*(w r*(r:ℝ)^(-1+δ)) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro r hr _
      exact mul_nonneg (Real.rpow_nonneg hT.le _) (mul_nonneg (hw r hr) (Real.rpow_nonneg (by positivity) _))
    apply Hsum.trans'
    apply sum_le_sum
    intro r hr
    have hr0:(0:ℝ)<r:=by exact_mod_cast (hS r (mem_filter.mp hr).1)
    have H:=Real.rpow_le_rpow hT.le (mem_filter.mp hr).2.le hδ.le
    have E : (r:ℝ)^(-1+δ)=(r:ℝ)⁻¹*(r:ℝ)^δ := by rw [Real.rpow_add hr0,Real.rpow_neg_one]
    rw [E,Real.rpow_neg hT.le]
    have ht0 : 0<T^δ:=by positivity
    have HW:=hw r (mem_filter.mp hr).1
    rw [div_eq_mul_inv]
    calc
      _ = w r*(r:ℝ)⁻¹*1 := by ring
      _ ≤ w r*(r:ℝ)⁻¹*((r:ℝ)^δ/T^δ):=mul_le_mul_of_nonneg_left ((le_div_iff₀ ht0).mpr (by simpa using H)) (by positivity)
      _=_:=by ring
  · intro q _
    exact ⟨normalized_char_kernel,char_bilinear_local⟩
  · intro q _
    have hcount : Fintype.card (DirichletCharacter ℂ q)=q.totient := by
      have H:=char_unit_kernel_local (q:=q) 1 1
      simp at H
      exact_mod_cast H
    constructor
    · intro u v
      simp_rw [char_unit_norm_local,one_mul]
      have ht : (q.totient:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
      simp [hcount,ht]
    · intro a b
      rw [char_bilinear_local]
      rw [norm_mul,Complex.norm_div,norm_one,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (by simp_rw [norm_mul];rfl)) (by positivity)
