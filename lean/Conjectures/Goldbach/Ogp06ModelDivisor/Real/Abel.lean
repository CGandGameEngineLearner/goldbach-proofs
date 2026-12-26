import Conjectures.Goldbach.Ogp06ModelDivisor.Spectral.Bands

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

variable {a₀ : ℕ → ℂ} {χ₀ : DirichletCharacter ℂ N}

def dyadic (δ : ℝ) (M n : ℕ) := (n:ℂ)*phase δ n/(2*M)

lemma dyadic_norm (ht : n ≤ 2*M) (hn : 0 < n) (δ : ℝ) : ‖dyadic δ M n‖ ≤ 1 := by
  rw [dyadic,norm_div,norm_mul,phase_unit δ hn,Complex.norm_natCast,mul_one,
    norm_mul,Complex.norm_natCast,Complex.norm_ofNat]
  exact div_le_one_of_le₀ (by exact_mod_cast ht) (by positivity)

lemma dyadic_step (h : |δ| ≤ 8) (hn : 0 < n) (M : ℕ) :
    ‖dyadic δ M (n+1) - dyadic δ M n‖ ≤ 9/M := by
  have hu : ‖(n:ℂ)*(phase δ (n+1) - phase δ n)‖ ≤ 8 := by
    rw [norm_mul,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (phase_step hn δ)
      (Nat.cast_nonneg _)).trans (by rw [mul_div_cancel₀ _ (by positivity)];exact h)
  have he : ‖((n+1:ℕ):ℂ)*phase δ (n+1)-(n:ℂ)*phase δ n‖ ≤ 9 := by
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_sub_right_comm,← mul_sub]
    exact (norm_add_le _ _).trans (by rw [phase_unit _ (Nat.succ_pos _)];linarith only [hu])
  rw [dyadic,dyadic,← sub_div,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_natCast]
  rcases M.eq_zero_or_pos with hM|hM
  · simp [hM]
  exact div_le_div₀ (by norm_num) he (by positivity) (by linarith [Nat.cast_nonneg M (α:=ℝ)])

def supportTerm (Z : Column) (χ : DirichletCharacter ℂ Q) (t : ℝ) (n : ℕ) :=
  Z.value n / n * tw χ t n

lemma dyadic_eq (Z : Column) (ht : 0 < m) (hc : Z.value m ≠ 0 → m.Coprime a)
    (M : ℕ) (χ : DirichletCharacter ℂ Q) (t x : ℝ) :
    (M:ℂ)⁻¹ * (χ (m:ZMod Q) * (if m.Coprime a then (1:ℂ) else 0) * Z.value m *
      phase t m) = 2 * (supportTerm Z χ x m * dyadic (t-x) M m) := by
  by_cases h : Z.value m = 0
  · simp [supportTerm,h]
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hp : phase x m * phase (t-x) m = phase t m := by
    rw [phase_spin ht,phase_spin ht,phase_spin ht,spin,spin,spin,← Complex.exp_add]
    congr 1
    push_cast;ring
  rw [ite_eq_left (hc h),← hp,supportTerm,tw,dyadic,div_eq_mul_inv,
     div_eq_mul_inv,mul_inv_rev]
  field_simp
  <;> ring

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

variable {a₀ : ℕ → ℂ} {χ₀ : DirichletCharacter ℂ N}

variable {Z : Column}

lemma clip_eval (Z : Column) (hc : ∀ n, Z.value n ≠ 0 → n.Coprime a)
    (M u : ℕ) (χ : DirichletCharacter ℂ Q) (t x : ℝ) :
    shortPoly M a (clip Z u) 0 Q χ t =
      2 * ∑ n ∈ Ioc M (min (2*M) u), supportTerm Z χ x n * dyadic (t-x) M n := by
  have hs : Ioc M (min (2*M) u) ⊆ Ioc M (2*M) :=
    Ioc_subset_Ioc le_rfl (min_le_left _ _)
  rw [shortPoly,add_zero,mul_sum,← sum_subset hs ?_,mul_sum]
  · refine sum_congr rfl fun n hn => ?_
    have ht := mem_Ioc.mp hn
    have hu := (le_min_iff.mp ht.2).2
    simp only [clip,ite_eq_left hu]
    exact dyadic_eq Z (by omega) (hc n) M χ t x
  intro n hn hn'
  have h₁ := mem_Ioc.mp hn
  have hu : ¬n ≤ u := fun h => hn' (mem_Ioc.mpr ⟨h₁.1,le_min h₁.2 h⟩)
  simp [clip,hu]

lemma clip_bound (hM : 0 < M) (hc : ∀ n, Z.value n ≠ 0 → n.Coprime a)
    (h : |t-x| ≤ 8) (u : ℕ)
    (hf : ∀ v : ℕ, 0 < v → ‖∑ n ∈ range (v+1),supportTerm Z χ x n‖ ≤ R) (hr : 0 ≤ R) :
    ‖shortPoly M a (clip Z u) 0 Q χ t‖ ≤ 22*R := by
  have hh := abel_short hM le_rfl (min_le_left (2*M) u) hr (show (0:ℝ) ≤ 9 by norm_num)
    (supportTerm Z χ x) (dyadic (t-x) M)
    (fun _ hn => hf _ (hM.trans_le (mem_Icc.mp hn).1))
    (fun _ hn => dyadic_norm ((mem_Ioc.mp hn).2.trans (min_le_left _ _))
      (hM.trans (mem_Ioc.mp hn).1) _)
    (fun _ hn => dyadic_step h (hM.trans (mem_Ioc.mp hn).1) _)
  rw [clip_eval Z hc M u χ t x,norm_mul,Complex.norm_ofNat]
  linarith only [hh]

lemma supportTerm_bound (Z : Column) (χ : DirichletCharacter ℂ Q) (x : ℝ) (hn : 0 < n) :
    ‖supportTerm Z χ x n‖ ≤ 1/(n:ℝ) := by
  rw [supportTerm,norm_mul,norm_div,Complex.norm_natCast]
  exact (mul_le_of_le_one_right (by positivity) (tw_bd _ _ hn)).trans
    (div_le_div_of_nonneg_right (Z.bound _) (by positivity))

lemma supportTerm_ne (h : supportTerm Z χ x n ≠ 0) : Z.value n ≠ 0 := by
  intro ht;simp [supportTerm,ht] at h

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

variable {a₀ : ℕ → ℂ} {χ₀ : DirichletCharacter ℂ N}

lemma grow_domain :
    ∀ᶠ H : ℕ in atTop, ∀ M : ℕ, exp (offset H) ≤ 2*(M:ℝ) → (M:ℝ) ≤ sizeAt (95/100) H →
      SmallSide poolParam H M := by
  have ht : 0 < (92/100:ℝ) := by norm_num
  have ht' := ((tendsto_rpow_atTop ht).comp logs).eventually_ge_atTop 100
  filter_upwards [ht',logs.eventually_ge_atTop 1, floor_big 1,
    compare_exp 2 1 ht (show (92/100:ℝ) < 93/100 by norm_num [poolParam]),
    compare_power (20*50000) (show 1-poolParam/8 < (92/100:ℝ) by norm_num [poolParam]),
    compare_power 2 (show 1/2-poolParam/8 < (92/100:ℝ) by norm_num [poolParam]),
    size_below (show 95/100 < 1 by norm_num [poolParam]) (show (0:ℝ)<1/100 by norm_num)]
    with H ht1 hL hfloor ha hg hr hb M hM hM'
  let x := Real.log H ^ ((92/100:ℝ))
  change 100 ≤ x at ht1
  change 2 * Real.exp (1*x) ≤ exp (offset H) at ha
  rw [one_mul] at ha
  have hlow : Real.exp x ≤ M := by linarith only [ha,hM]
  have hm : 16 ≤ (M:ℝ) := by linarith only [Real.add_one_le_exp x,hlow,ht1]
  have hp : 0 < (M:ℝ) := by linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hlow
  rw [Real.log_exp] at hlog
  refine ⟨hm,?_,?_,?_,?_,hM'.trans hb⟩
  · rw [Real.rpow_def_of_pos hp]
    linarith only [ht1,hlog,Real.add_one_le_exp (Real.log M * (1/50))]
  · rw [Real.rpow_def_of_pos hp,Real.exp_le_exp]
    change _ ≤ x at hg
    linarith only [hg,hlog]
  · exact (Real.exp_le_exp.mpr hr).trans hlow
  · rw [Real.rpow_one] at hfloor
    exact hfloor.trans ((Real.exp_le_exp.mpr
      (Real.rpow_le_rpow_of_exponent_le hL (by linarith : 1/2 ≤ (92/100:ℝ)))).trans hlow)

variable {Z : Column}

def Valid (H : ℕ) (Z : Column) := ∀ n, Z.value n ≠ 0 → n ∈ domain H ∧
  ∀ p ∈ n.primeFactors, sizeAt (50/100) H < p

lemma raw_valid (hb : basket H ⊆ domain H) (hl : 1 ≤ log H)
    (he : Z.value = raw W H s) : Valid H Z := by
  intro n hn
  rw [he] at hn
  exact ⟨(raw_mem hn).elim (fun h => hb h) (fun h => carrier_domain H h),
    fun _ hp => raw_rough hl hn hp⟩

lemma Valid.rough (h : Valid H Z) (hl : 1 ≤ log H) (M : ℕ) : Rough poolParam H M Z := by
  intro n _ hn p hp
  exact (Nat.floor_lt (Real.exp_pos _).le).mpr ((sizeAt_mono hl
    (by norm_num [poolParam])).trans_lt ((h n hn).2 p hp))

lemma Valid.first (h : Valid H Z) (hl : 1 ≤ log H) : Z.value 1 = 0 := by
  by_contra hn
  have hh := (mem_domain.mp (h 1 hn).1).1
  rw [Nat.cast_one] at hh
  have ht := zero_lt_one.trans_le hl
  exact hh.not_ge (Real.one_le_exp (by unfold offset;positivity))

lemma valid_size : ∀ᶠ H : ℕ in atTop, ∀ Z, Valid H Z → ∀ M : ℕ,
    (∃ m ∈ Ioc M (2*M), Z.value m ≠ 0) → SmallSide poolParam H M := by
  filter_upwards [grow_domain,carrier_cap] with H hh hu Z hz M hm
  obtain ⟨m,hm,he⟩ := hm
  obtain ⟨hl,ht⟩ := mem_domain.mp (hz m he).1
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hm
  exact hh M (hl.le.trans (by exact_mod_cast h₂)) ((Nat.cast_le.mpr h₁.le).trans (ht.trans hu))

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

variable {a₀ : ℕ → ℂ} {χ₀ : DirichletCharacter ℂ N}

lemma local_harmonic (ha : 0 < a) (hb : a ≤ b) :
    ∑ n ∈ Icc a b, 1/(n:ℝ) ≤ 1/(b:ℝ) + 2*(log b-log a) := by
  have h₀ : Icc a b = insert b (Ico a b) := by ext i;simp;omega
  rw [h₀,sum_insert (by simp),← sum_Ico_sub (fun n : ℕ => log n) hb,mul_sum]
  refine add_le_add le_rfl (sum_le_sum fun n hn => ?_)
  have hn := ha.trans_le (mem_Ico.mp hn).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_step' hn) (by norm_num : (0:ℝ) ≤ 2))
  push_cast;field_simp
  linarith [show 1 ≤ (n:ℝ) by exact_mod_cast hn]

lemma any_harmonic (hb : 0 ≤ B) (he : 0 ≤ E) (hs : ∀ n ∈ S, 0 < n ∧ 1/(n:ℝ) ≤ B)
    (hc : ∀ a ∈ S, ∀ b ∈ S, log b-log a ≤ E) :
    (∑ n ∈ S, 1/(n:ℝ)) ≤ B+2*E := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty];positivity
  have ha := S.min'_mem h
  have hu := S.max'_mem h
  have ht : S ⊆ Icc (S.min' h) (S.max' h) :=
    fun p hp => mem_Icc.mpr ⟨S.min'_le p hp,S.le_max' p hp⟩
  exact (sum_le_sum_of_subset_of_nonneg ht (fun p _ _ => by positivity)).trans
    ((local_harmonic (hs _ ha).1 (S.le_max' _ ha)).trans
      (add_le_add (hs _ hu).2 (mul_le_mul_of_nonneg_left (hc _ ha _ hu) (by norm_num))))

def coord (H n : ℕ) := (log n - offset H) / stride H

lemma domain_log (hn : n ∈ domain H) : offset H < log n ∧ log n ≤ offset H + stride H := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (domain_pos hn)
  obtain ⟨hh,hu⟩ := mem_domain.mp hn
  exact ⟨(Real.lt_log_iff_exp_lt hp).mpr hh,(Real.log_le_iff_le_exp hp).mpr hu⟩

lemma coord_domain (hl : 1 ≤ log H) (hn : n ∈ domain H) : 0 ≤ coord H n ∧ coord H n ≤ 1 := by
  have ht := zero_lt_one.trans_le (stride_big hl)
  obtain ⟨hx,hu⟩ := domain_log hn
  exact ⟨div_nonneg (sub_nonneg.mpr hx.le) ht.le,div_le_one_of_le₀ (by linarith) ht.le⟩

lemma domain_harmonic (hl : 1 ≤ log H) :
    (∑ n ∈ domain H, 1/(n:ℝ)) ≤ 3*stride H := by
  refine (any_harmonic (B:=1) (E:=stride H) zero_le_one (zero_le_one.trans (stride_big hl))
    (fun n hn => ⟨domain_pos hn,one_div_le_one_div_of_le zero_lt_one
      (show (1:ℝ) ≤ n by exact_mod_cast domain_pos hn) |>.trans_eq (by simp)⟩) ?_).trans
    (by linarith only [stride_big hl])
  intro a ha b hb
  linarith only [(domain_log ha).1,(domain_log hb).2]

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

variable {a₀ : ℕ → ℂ} {χ₀ : DirichletCharacter ℂ N}

def stepAt (y x : ℝ) := if x ≤ y then (1:ℝ) else 0

def steps (y : ℝ) (M r : ℕ) := stepAt y (r/M)

def wall (η y x : ℝ) := if |x-y| ≤ η then (1:ℝ) else 0

lemma step_bound (x y : ℝ) : 0 ≤ stepAt y x ∧ stepAt y x ≤ 1 := by
  unfold stepAt;split <;> norm_num

lemma wall_nn (η y x : ℝ) : 0 ≤ wall η y x := by unfold wall;split <;> norm_num

lemma step_abs (y x t : ℝ) : |stepAt y x-stepAt y t| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith only [(step_bound x y).1,(step_bound x y).2,
    (step_bound t y).1,(step_bound t y).2]

lemma fejer_step (hm : 0 < M) (he : 0 < η) (hx : η ≤ x) (hu : x ≤ 1-η)
    (hy : η ≤ |x-y|) :
    |stepAt y x - interp M (steps y M) x| ≤ 1/(M*η^2) := by
  have hh (r : ℕ) (hr : r ∈ range M) :
      fejer M (x-r/M)*(|stepAt y x - steps y M r|-0) ≤ 1/(M*η)^2 := by
    rw [sub_zero]
    rcases le_or_gt η |x-r/M| with h|h
    · refine (mul_le_of_le_one_right (fejer_pos _ _) (step_abs _ _ _)).trans
        (fejer_far M he h ?_)
      have hh : (r:ℝ)/M ≤ 1 := div_le_one_of_le₀
        (Nat.cast_le.mpr (mem_range.mp hr).le) (by positivity)
      have hr' : 0 ≤ (r:ℝ)/M := by positivity
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have ht : stepAt y x = steps y M r := by
      unfold steps stepAt
      have hv := abs_lt.mp h
      rcases le_abs.mp hy with hh|hh <;> split_ifs <;> first | rfl | linarith
    rw [ht,sub_self,abs_zero,mul_zero];positivity
  have hb := fejer_price (B:=0) (C:=1) (f:=fun r => |stepAt y x - steps y M r|)
    hm he x hh
  rw [zero_add] at hb
  calc
    _ = |∑ r ∈ range M, fejer M (x-r/M)*(stepAt y x-steps y M r)| := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,fejer_sum hm,one_mul,interp]
    _ ≤ _ := (abs_sum_le_sum_abs _ _).trans (by
      simp only [abs_mul,abs_of_nonneg (fejer_pos _ _)];exact hb)

lemma step_error (hm : 0 < M) (he : 0 < η) (hx : 0 ≤ x) (hu : x ≤ 1) (y : ℝ) :
    |stepAt y x - interp M (steps y M) x| ≤ 1/(M*η^2)+wall η 0 x+wall η 1 x+wall η y x := by
  have hh := interp_bd (c:=steps y M) hm (C:=1) (fun _ => step_bound _ _) x
  have ht : |stepAt y x - interp M (steps y M) x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [hh.1,hh.2,(step_bound x y).1,(step_bound x y).2]
  have h₁ := wall_nn η 0 x
  have h₂ := wall_nn η 1 x
  have h₃ := wall_nn η y x
  have hp : (0:ℝ) ≤ 1/(M*η^2) := by positivity
  rcases le_or_gt x η with h|h
  · have hv : wall η 0 x = 1 := by rw [wall,sub_zero,abs_of_nonneg hx,ite_eq_left h]
    linarith only [hp,ht,hv,h₂,h₃]
  rcases le_or_gt (1-η) x with g|g
  · have hv : wall η 1 x = 1 := by
      rw [wall,ite_eq_left (abs_le.mpr ⟨by linarith,by linarith⟩)]
    linarith only [hp,ht,hv,h₁,h₃]
  rcases le_or_gt |x-y| η with e|e
  · have hv : wall η y x = 1 := ite_eq_left e
    linarith only [hp,ht,hv,h₁,h₂]
  linarith only [fejer_step hm he h.le g.le e.le,h₁,h₂,h₃]

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

variable {a₀ : ℕ → ℂ} {χ₀ : DirichletCharacter ℂ N}

def sampled (H : ℕ) (f : ℕ → ℂ) (l : ℤ) :=
  ∑ n ∈ domain H, f n * Model.character l (coord H n)

lemma localized (H M r : ℕ) (f : ℕ → ℂ) :
    localize M r (sampled H f) =
    ∑ n ∈ domain H, f n * (fejer M (coord H n-r/M):ℂ) := by
  simp only [localize,sampled,fejer_expansion,sum_mul,← mul_div_assoc,
    mul_assoc,← sum_div,mul_sum]
  apply congrArg (fun t : ℂ => t / (M:ℂ)^2)
  rw [sum_comm (s:=domain H)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

lemma apply_freq (H M : ℕ) (f : ℕ → ℂ) (c : ℕ → ℝ) :
    Model.combine M c (sampled H f) =
    ∑ n ∈ domain H, f n * (interp M c (coord H n):ℂ) := by
  simp only [Model.combine,localized,interp,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma interp_bound (hm : 0 < M) (h : ∀ i ∈ range M, ∀ j ∈ range M,
    ‖sampled H f ((i:ℤ)-j)‖ ≤ E) (y : ℝ) :
    ‖∑ n ∈ domain H, f n * (interp M (steps y M) (coord H n):ℂ)‖ ≤ M*E := by
  have hh : Nearby M (sampled H f) (fun _ => 0) E := by
    intro i hi j hj
    rw [sub_zero];exact h i hi j hj
  have hu : ∀ r ∈ range M, |steps y M r| ≤ 1 := fun r _ =>
    (abs_of_nonneg (step_bound _ _).1).trans_le (step_bound _ _).2
  have hz : Model.combine M (steps y M) (fun _ => 0) = 0 := by simp [Model.combine,localize]
  have ht := hh.total hm hu
  rw [hz,sub_zero,one_mul,apply_freq] at ht
  exact ht

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

variable {a₀ : ℕ → ℂ} {χ₀ : DirichletCharacter ℂ N}

lemma wall_bound (hl : 1 ≤ log H) (he : 0 < η) (hh : 1/η ≤ exp (offset H)) (y : ℝ) :
    (∑ n ∈ domain H, 1/(n:ℝ) * wall η y (coord H n)) ≤ 5 * stride H * η := by
  let S := (domain H).filter fun n => |coord H n-y| ≤ η
  have ht := zero_lt_one.trans_le (stride_big hl)
  have hs (n : ℕ) (hn : n ∈ S) : 0 < n ∧ 1/(n:ℝ) ≤ η := by
    have hv := (mem_filter.mp hn).1
    have hu := domain_pos hv
    exact ⟨hu,(div_le_iff₀ (by positivity)).mpr ((div_le_iff₀ he).mp
      (hh.trans (mem_domain.mp hv).1.le) |>.trans_eq (mul_comm _ _))⟩
  have hx (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) :
      log b - log a ≤ 2 * stride H * η := by
    have hu : coord H b - coord H a ≤ 2*η := by
      linarith only [(abs_le.mp (mem_filter.mp ha).2).1,(abs_le.mp (mem_filter.mp hb).2).2]
    rw [coord,coord,← sub_div,div_le_iff₀ ht] at hu
    linarith only [hu]
  simp only [wall,mul_ite,mul_one,mul_zero,← sum_filter]
  exact (any_harmonic he.le (by positivity) hs hx).trans
    (by linarith only [le_mul_of_one_le_left he.le (stride_big hl)])

def defect (H M : ℕ) (η : ℝ) := 3*stride H * (1/(M*η^2)) + 15*stride H * η

lemma all_walls (hl : 1 ≤ log H) (hm : 0 < M) (he : 0 < η) (hh : 1/η ≤ exp (offset H))
    (y : ℝ) :
    (∑ n ∈ domain H, 1/(n:ℝ)*|stepAt y (coord H n)-interp M (steps y M) (coord H n)|) ≤
    defect H M η := by
  refine (sum_le_sum (s:=domain H) (fun n hn => mul_le_mul_of_nonneg_left
    (step_error hm he (coord_domain hl hn).1 (coord_domain hl hn).2 y)
    (show (0:ℝ) ≤ 1/n by positivity))).trans ?_
  simp only [mul_add,sum_add_distrib,← sum_mul]
  unfold defect
  linarith only [wall_bound hl he hh 0,wall_bound hl he hh 1,wall_bound hl he hh y,
    mul_le_mul_of_nonneg_right (domain_harmonic hl) (show (0:ℝ) ≤ 1/(M*η^2) by positivity)]

lemma error_interp (hl : 1 ≤ log H) (hm : 0 < M) (he : 0 < η) (hh : 1/η ≤ exp (offset H))
    (hf : ∀ n ∈ domain H, ‖f n‖ ≤ 1/(n:ℝ)) (y : ℝ) :
    ‖(∑ n ∈ domain H, f n * (stepAt y (coord H n):ℂ)) -
    ∑ n ∈ domain H, f n * (interp M (steps y M) (coord H n):ℂ)‖ ≤ defect H M η := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun n hn => ?_) (all_walls hl hm he hh y))
  rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hf _ hn) (abs_nonneg _)

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

variable {a₀ : ℕ → ℂ} {χ₀ : DirichletCharacter ℂ N}

lemma step_coord (hl : 1 ≤ log H) (hn : n ∈ domain H) (hu : 0 < u) :
    stepAt (coord H u) (coord H n) = if n ≤ u then 1 else 0 := by
  have he : coord H n ≤ coord H u ↔ n ≤ u := by
    rw [coord,coord,div_le_div_iff_of_pos_right (zero_lt_one.trans_le (stride_big hl)),
      sub_le_sub_iff_right,Real.log_le_log_iff (Nat.cast_pos.mpr (domain_pos hn))
        (Nat.cast_pos.mpr hu),Nat.cast_le]
  simp only [stepAt,he]

lemma step_eval (hl : 1 ≤ log H) (hs : ∀ n, f n ≠ 0 → n ∈ domain H) (hu : 0 < u) :
    (∑ n ∈ range (u+1), f n) =
    ∑ n ∈ domain H, f n * (stepAt (coord H u) (coord H n):ℂ) := by
  have he : {n ∈ domain H | n ≤ u} ⊆ range (u+1) := fun n hn =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hn).2)
  rw [← sum_subset he ?_,sum_filter]
  · exact sum_congr rfl fun n hn => by
      rw [step_coord hl hn hu]
      split <;> simp
  intro n hn ht
  by_contra h
  exact ht (mem_filter.mpr ⟨hs n h,Nat.le_of_lt_succ (mem_range.mp hn)⟩)

lemma prefix_from_grid (hl : 1 ≤ log H) (hm : 0 < M) (he : 0 < η) (hh : 1/η ≤ exp (offset H))
    (hf : ∀ n ∈ domain H, ‖f n‖ ≤ 1/(n:ℝ)) (hs : ∀ n, f n ≠ 0 → n ∈ domain H)
    (h : ∀ i ∈ range M, ∀ j ∈ range M, ‖sampled H f ((i:ℤ)-j)‖ ≤ E) (hu : 0 < u) :
    ‖∑ n ∈ range (u+1), f n‖ ≤ defect H M η + M*E := by
  rw [step_eval hl hs hu]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (error_interp hl hm he hh hf _)
    (interp_bound hm h _))

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

variable {a₀ : ℕ → ℂ} {χ₀ : DirichletCharacter ℂ N}

lemma phase_freq (hn : 0 < n) (H : ℕ) (i l : ℤ) :
    phase (freq (stride H) i) n * Model.character l (coord H n) =
      phase (freq (stride H) (i+l)) n * spin (freq (stride H) l) (-offset H) := by
  rw [phase_spin hn,phase_spin hn,Model.character,spin,spin,spin,← Complex.exp_add,← Complex.exp_add]
  congr 1
  unfold freq coord
  push_cast
  ring

lemma shift_eval (H : ℕ) (f : ℕ → ℂ) (χ : DirichletCharacter ℂ Q) (i l : ℤ) :
    ‖sampled H (fun n => f n / n * tw χ (freq (stride H) i) n) l‖ =
    ‖evaluation (domain H) f (tw χ (freq (stride H) (i+l)))‖ := by
  let c := spin (freq (stride H) l) (-offset H)
  have he : ‖c‖ = 1 := spin_norm _ _
  conv_rhs => rw [← mul_one ‖_‖,← he,← norm_mul,evaluation,sum_mul]
  apply congrArg (fun z : ℂ => ‖z‖)
  unfold sampled
  refine sum_congr rfl fun n hn => ?_
  simp only [tw,mul_assoc]
  rw [phase_freq (domain_pos hn)]

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

variable {a₀ : ℕ → ℂ} {χ₀ : DirichletCharacter ℂ N}

lemma freq_add (T : ℝ) (i l : ℤ) : freq T (i+l) = freq T i + freq T l := by
  simp only [freq,Int.cast_add];ring

lemma near_index (h : 1 ≤ T) (t : ℝ) : ∃ i : ℤ, |t-freq T i| ≤ 8 := by
  let i := ⌊t*T/(2*π)⌋
  have h₁ : (i:ℝ) ≤ t*T/(2*π) := Int.floor_le _
  have h₂ : t*T/(2*π) < (i:ℝ)+1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at h₁
  rw [div_lt_iff₀ (by positivity)] at h₂
  have ht := zero_lt_one.trans_le h
  have hu : freq T i ≤ t := (div_le_iff₀ ht).mpr (by linarith only [h₁])
  refine ⟨i,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hu),sub_le_comm,freq,le_div_iff₀ ht]
  linarith only [h₂,h,Real.pi_lt_four]

lemma freq_distance (h : 1 ≤ T) (hi : a ∈ range M) (hj : b ∈ range M)
    (ht : |t-freq T i| ≤ 8) : |t-freq T (i+((a:ℤ)-b))| ≤ 8+8*M := by
  have h₁ : |((a:ℝ)-b)| ≤ M := abs_le.mpr ⟨by
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr (mem_range.mp hj).le,Nat.cast_nonneg a (α:=ℝ)],by
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr (mem_range.mp hi).le,Nat.cast_nonneg b (α:=ℝ)]⟩
  rw [freq_add,← sub_sub]
  refine (abs_sub _ _).trans (add_le_add ht ?_)
  rw [freq,abs_div,abs_of_pos (zero_lt_one.trans_le h),abs_mul,abs_of_pos (by positivity : 0 < 2*π),
    Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  exact (div_le_self (by positivity) h).trans
    (mul_le_mul (by linarith only [Real.pi_lt_four]) h₁ (abs_nonneg _) (by norm_num))

lemma freq_window (hl : 1 ≤ log H) (hi : a ∈ range M) (hj : b ∈ range M)
    (ht : |t-freq (stride H) i| ≤ 8) (hu : |t| ≤ (H:ℝ)^2)
    (hv : log H ^ (6:ℝ)+(8+8*M) ≤ |t|) :
    log H ^ (6:ℝ) ≤ |freq (stride H) (i+((a:ℤ)-b))| ∧
    |freq (stride H) (i+((a:ℤ)-b))| ≤ 2*(H:ℝ)^2 := by
  let x := freq (stride H) (i+((a:ℤ)-b))
  have h₁ : |t-x| ≤ 8+8*M := freq_distance (stride_big hl) hi hj ht
  have h₂ : |t|-|x| ≤ |t-x| := abs_sub_abs_le_abs_sub _ _
  have h₃ := abs_sub_abs_le_abs_sub x t
  rw [abs_sub_comm x t] at h₃
  change _ ≤ |x| ∧ |x| ≤ _
  constructor <;> linarith only [h₁,h₂,h₃,hv,hu,Real.one_le_rpow hl (show (0:ℝ)≤6 by norm_num)]

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

variable {a₀ : ℕ → ℂ} {χ₀ : DirichletCharacter ℂ N}

def width (p : ℕ) := (p:ℝ) + 4
def precision (p : ℕ) := 4*width p
def threshold (p : ℕ) := 3*width p+2

lemma width_min (p : ℕ) : 4 ≤ width p := by unfold width;linarith [Nat.cast_nonneg p (α:=ℝ)]

lemma prec_min (p : ℕ) : 1 ≤ precision p := by
  unfold precision;linarith only [width_min p]

lemma threshold_nn (p : ℕ) : 0 ≤ threshold p := by unfold threshold width;positivity

lemma approx_cost (hl : 1 ≤ log H) (_hb : 4 ≤ B)
    (hm : log H ^ (3*B) ≤ M) (hm' : (M:ℝ) ≤ 2*log H ^ (3*B)) :
    22 * (defect H M (log H ^ (-B)) + M*(2*log H ^ (-(4*B)))) ≤
    484 * log H ^ (1-B) := by
  have ht := zero_lt_one.trans_le hl
  have hu : stride H ≤ log H := (Real.rpow_le_rpow_of_exponent_le hl
    (show (948/1000:ℝ)≤1 by norm_num)).trans_eq (Real.rpow_one _)
  have hs := zero_lt_one.trans_le (stride_big hl)
  have he : 1/((M:ℝ)*(log H ^ (-B))^2) ≤ log H ^ (-B) := by
    have hh : 0 < (M:ℝ) := lt_of_lt_of_le (by positivity) hm
    rw [div_le_iff₀ (by positivity),mul_left_comm,← pow_succ',← Real.rpow_mul_natCast ht.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity))
    rw [← Real.rpow_add ht,show 3*B + -B*((3:ℕ):ℝ)=0 by push_cast;ring,Real.rpow_zero]
  have hx : log H * log H ^ (-B) = log H ^ (1-B) := by rw [sub_eq_add_neg,Real.rpow_add ht,Real.rpow_one]
  have hy : (M:ℝ)*(2*log H ^ (-(4*B))) ≤ 4*log H ^ (-B) := by
    refine (mul_le_mul_of_nonneg_right hm' (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm,← Real.rpow_add ht,show 3*B+ -(4*B)= -B by ring]
    ring
  have hz := Real.rpow_le_rpow_of_exponent_le hl (show -B ≤ 1-B by linarith)
  have hv := mul_le_mul hu he (by positivity) ht.le
  have hv' := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ log H ^ (-B))
  unfold defect
  linarith only [hy,hv,hv',hx,hz]

structure Params (H p M : ℕ) (η : ℝ) : Prop where
  count : 0 < M
  eta : 0 < η
  room : 1/η ≤ exp (offset H)
  reach : log H ^ (6:ℝ)+(8+8*M) ≤ log H ^ (threshold p)
  price : 22 * (defect H M η + M*(2*log H ^ (-precision p))) ≤ log H ^ (-(p:ℝ))

theorem parameters (p : ℕ) : ∀ᶠ H : ℕ in atTop, ∃ M η, Params H p M η := by
  let B := width p
  have hb : 4 ≤ B := width_min _
  filter_upwards [logs.eventually_ge_atTop 1,sizeAt_pow (show (0:ℝ)<93/100 by norm_num) B,
    compare_power 25 (show 3*B < 3*B+2 by linarith),
    compare_power 484 (show 1-B < -(p:ℝ) by unfold B width;linarith)]
    with H hl hh ht hu
  let M := ⌈log H ^ (3*B)⌉₊
  have hp := zero_lt_one.trans_le hl
  have hm : log H ^ (3*B) ≤ M := Nat.le_ceil _
  have hv := Real.one_le_rpow hl (show 0 ≤ 3*B by linarith)
  have hm' : (M:ℝ) ≤ 2*log H ^ (3*B) := by
    have h₁ : (M:ℝ) < log H ^ (3*B)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hv,h₁]
  refine ⟨M,log H ^ (-B),Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm),by positivity,
    ?_,?_,(approx_cost hl hb hm hm').trans hu⟩
  · rw [Real.rpow_neg hp.le,one_div,inv_inv]
    exact hh
  change _ ≤ log H ^ (3*B+2)
  have h₁ := Real.rpow_le_rpow_of_exponent_le hl (show 6 ≤ 3*B by linarith)
  linarith only [h₁,hm',hv,ht]

end OGP.Spectrum
end
end

section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Spectrum

variable {H N k Q a b d p q j n m M u v : ℕ} {χ : DirichletCharacter ℂ Q}
  {A B C D E K L R T U X Y x y t w δ ε η α β : ℝ} {z c : ℂ} {f g : ℕ → ℂ}
  {W : ℕ → ℝ} {S I J : Finset ℕ}
open Real (exp log)

variable {i l : ℤ} {r : ℕ} {ψ : DirichletCharacter ℂ r}

variable {a₁ a₂ : Mode} {F G : Mode → ℂ} {s : Finset Mode}

variable {a₀ : ℕ → ℂ} {χ₀ : DirichletCharacter ℂ N}

variable {Z : Column}

lemma around_sample (hl : 1 ≤ log H) (hb : basket H ⊆ domain H)
    (hz : Z.value = raw W H s) (hs : Projected W H (p:ℝ) (precision p) s)
    (hp : Params H p M η) (hq : 0 < Q) (hq' : (Q:ℝ) ≤ log H ^ (p:ℝ))
    (χ : DirichletCharacter ℂ Q) (ht : log H ^ (threshold p) ≤ |t|) (ht' : |t| ≤ (H:ℝ)^2)
    (hn : |t-freq (stride H) i| ≤ 8) (ha : a ∈ range M) (hb' : b ∈ range M) :
    ‖sampled H (supportTerm Z χ (freq (stride H) i)) ((a:ℤ)-b)‖ ≤
      2*log H ^ (-precision p) := by
  let mode₀ : Mode := ⟨Q,hq,χ,i+((a:ℤ)-b)⟩
  have hh := freq_window hl ha hb' hn ht' (hp.reach.trans ht)
  have he : Active H (p:ℝ) mode₀ := ⟨⟨hq',hh.2⟩,hh.1⟩
  have h₁ := raw_eval hl hb hs he
  rw [← hz] at h₁
  exact le_trans (shift_eval H Z.value χ i ((a:ℤ)-b)).le h₁

lemma projected_high (hl : 1 ≤ log H) (hb : basket H ⊆ domain H)
    (hz : Z.value = raw W H s) (hs : Projected W H (p:ℝ) (precision p) s)
    (hp : Params H p M η) (hc : ∀ n, Z.value n ≠ 0 → n.Coprime a)
    (hm : 0 < m) (u : ℕ) :
    Double.high threshold p H a m (clip Z u) := by
  intro Q hq hq' χ t ht ht'
  obtain ⟨i,hi⟩ := near_index (stride_big hl) t
  have hv := raw_valid hb hl hz
  refine (clip_bound hm hc hi u ?_ ?_).trans hp.price
  · intro v hv'
    exact prefix_from_grid hl hp.count hp.eta hp.room
      (fun _ hn => supportTerm_bound _ _ _ (domain_pos hn))
      (fun _ hn => (hv _ (supportTerm_ne hn)).1) (fun _ ha _ hb' =>
        around_sample hl hb hz hs hp hq hq' χ ht ht' hi ha hb') hv'
  have ht₀ := zero_lt_one.trans_le hl
  have ht₁ := zero_lt_one.trans_le (stride_big hl)
  unfold defect
  have he₀ := hp.eta
  positivity

theorem short_column (f : Form N k χ₀ a₀) (p : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∃ (s : Finset Mode) (Z : Column),
      Projected (wt k a₀) H (p:ℝ) (precision p) s ∧ Z.value = raw (wt k a₀) H s ∧
      Gain.Fits (Double.high threshold p) poolParam H Z := by
  filter_upwards [project f (Nat.cast_nonneg p) (prec_min p),basket_domain,data_eventual f,
    parameters p,valid_size,logs.eventually_ge_atTop 3,
    sizeAt_pow (show (0:ℝ)<50/100 by norm_num) 1] with H hs hb hw hp hv hl ht
  rw [Real.rpow_one] at ht
  obtain ⟨s,hs⟩ := hs
  obtain ⟨M,η,hp⟩ := hp
  let Z : Column := ⟨raw (wt k a₀) H s,raw_unit hw hl hs⟩
  have hz := raw_valid (Z:=Z) hb hw.hl (show Z.value = raw (wt k a₀) H s from rfl)
  have hc : ∀ a : ℕ, 1 ≤ a → (a:ℝ) ≤ log H → ∀ n, Z.value n ≠ 0 → n.Coprime a :=
    fun _ ha ha' _ hn => raw_coprime hw.hl ht hn ha ha'
  refine ⟨s,Z,hs,rfl,⟨?_,hc⟩⟩
  intro a ha _ ha'
  refine ⟨hz.first hw.hl,fun m hm he => ⟨hv Z hz m he,?_,hz.rough hw.hl m⟩⟩
  exact projected_high hw.hl hb rfl hs hp (hc a ha ha') hm

end OGP.Spectrum
end
end
