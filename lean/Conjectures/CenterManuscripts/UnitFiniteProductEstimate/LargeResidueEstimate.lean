import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.DegreeOneEstimate

-- Stretch

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair
open NumberField Height Real Finset Feldman PrincipalPair
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r d c : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ}

structure Sizes (d c : ℕ) : Prop where
  two : 2 ≤ d
  pos : 1 ≤ c
  lo : d ≤ c^2
  hi : c^2 ≤ 2*d
  le : c ≤ d

lemma sizes (hd : 2 ≤ d) : ∃ c, Sizes d c := by
  let c := Nat.sqrt (d-1)+1
  have hc : (c-1)^2 ≤ d-1 := by rw [sq];exact Nat.sqrt_le _
  have he : d-1 < c^2 := by rw [sq];exact Nat.lt_succ_sqrt _
  have hp : 1 ≤ c := Nat.succ_pos _
  have hs : (c-1)^2 + 2*c = c^2+1 := by
    rw [show c = c-1+1 by omega]
    simp only [Nat.add_sub_cancel]
    ring
  refine ⟨c,hd,hp,by omega,?_,?_⟩
  · have hh : 4*c ≤ c^2+4 := by nlinarith [sq_nonneg ((c:ℤ)-2)]
    omega
  · have hh := Nat.le_self_pow (by decide : 2 ≠ 0) (c-1)
    omega

lemma Sizes.fifth (h : Sizes d c) : (c:ℝ)^5 ≤ 2*(d:ℝ)^4 := by
  have hh : (c:ℝ)^2 ≤ 2*d := by exact_mod_cast h.hi
  have hd : (2:ℝ) ≤ d := by exact_mod_cast h.two
  have hc : (c:ℝ) ≤ d := by exact_mod_cast h.le
  calc
    _ = ((c:ℝ)^2)^2*c := by ring
    _ ≤ (2*(d:ℝ))^2*d := by gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ (d:ℝ)^3 by positivity)]

def factor (c i : ℕ) := if i ≤ 3 then 1 else if i = 4 then c else c^2
def stretch (d c i : ℕ) := nodes i * d^3 * factor c i

lemma factor_bounds (h : Sizes d c) {i : ℕ} (hi : i < 5) :
    1 ≤ factor c i ∧ factor c i ≤ c ∧ factor c (i+1) ≤ factor c i * c ∧
    1 ≤ factor c (i+1) ∧ factor c (i+1) ≤ d^2 := by
  have hc := h.pos
  have hd := h.le
  have h2 : 1 ≤ c^2 := Nat.one_le_pow _ _ hc
  have hle := Nat.pow_le_pow_left hd 2
  have hle' := Nat.le_self_pow (by decide : 2 ≠ 0) c
  interval_cases i <;> norm_num [factor,pow_two] at * <;> omega

theorem schedule (h : Sizes d c) (hp : 0 < P) (hl : ∀ i, 1 ≤ L i)
    (hf : ∀ i, L i ≤ 750*(d*c)*P) (hv : ∏ i, L i = 562500*(d*c)^2*P) :
    LinearSchedule L (7000*d*P) (fun _ ↦ 6160000*d^3*c^2) (fun _ ↦ 91*P)
      (stretch d c 5) (mult 5*P+1) := by
  have hd := h.two
  have hc := h.pos
  refine ⟨fun _ _ ↦ le_rfl,fun _ _ ↦ le_rfl,?_,?_,?_⟩
  · norm_num [stretch,factor,nodes]
    linarith only [show 0 < d^3*c^2 by positivity]
  · simp [mult];omega
  intro ν hν S hS
  have hg (i : Option (Fin 2)) : 1 ≤ extDeg L (7000*d*P) i := by
    cases i with
    | none => exact Nat.succ_le_of_lt (by change 0 < 7000*d*P;positivity)
    | some j => exact hl j
  have hprod := (prod_le_prod_of_subset_of_one_le (subset_univ S) (fun i _ _ ↦ hg i))
  rw [Fintype.prod_option, show (∏ i, extDeg L (7000*d*P) (some i)) = 562500*(d*c)^2*P from hv] at hprod
  have hbig : 6 * (7000*d*P*(562500*(d*c)^2*P)) < 6160000*d^3*c^2 * (91*P+2).choose 2 := by
    linarith only [Nat.mul_le_mul_left (d^3*c^2) (Five.choose_lower (91*P)),
      show 0 < d^3*c^2*P^2 by positivity]
  rw [Fintype.card_fin] at hν ⊢
  interval_cases ν
  · obtain ⟨i,rfl⟩ := card_eq_one.mp hS
    have ht : extDeg L (7000*d*P) i ≤ 7000*(d*c)*P := by
      cases i with
      | none =>
        change 7000*d*P ≤ _
        gcongr
        exact Nat.le_mul_of_pos_right _ hc
      | some j => exact (hf j).trans (by gcongr;norm_num)
    norm_num [Nat.factorial]
    have hh : d*c ≤ d^3*c^2 := Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
      (Nat.le_self_pow (by decide) _)
    linarith only [ht,Nat.mul_le_mul_right P hh,show 0 < d^3*c^2 by positivity]
  · norm_num [Nat.factorial]
    change _ ≤ 7000*d*P*(562500*(d*c)^2*P) at hprod
    rw [add_assoc, show (1:ℕ)+1 = 2 by rfl]
    omega
  · norm_num [Nat.factorial]
    change _ ≤ 7000*d*P*(562500*(d*c)^2*P) at hprod
    omega
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair

-- StretchCost

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair
open NumberField Height Real Finset Feldman PrincipalPair
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r d c : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ}

lemma support (h : Sizes d c) (hp : 0 < P) :
    log (562500*(d*c)^2*P*(7000*d*P+1):ℕ) ≤ 30*(d:ℝ)^2*P := by
  have hd : (2:ℝ) ≤ d := by exact_mod_cast h.two
  have hc := h.pos
  have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
  have h1 := Five.log_num 3938062500 23 (by norm_num) (by decide)
  have h2 : (↑(562500*(d*c)^2*P*(7000*d*P+1):ℕ):ℝ) ≤
      (↑(3938062500:ℕ):ℝ)*(P:ℝ)^2 * d^5 := by
    have hl : (c:ℝ) ≤ d := by exact_mod_cast h.le
    push_cast
    calc
      _ ≤ 562500*((d:ℝ)*d)^2*P*(7001*d*P) := by gcongr; nlinarith
      _ = _ := by ring
  have hd' : 0 < d := by have := h.two;omega
  apply (log_le_log (by positivity) h2).trans
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast at *
  have h3 := mul_le_mul_of_nonneg_right (le_self_pow₀ (show (1:ℝ) ≤ d by linarith)
    (by decide : (2:ℕ) ≠ 0)) (Nat.cast_nonneg P)
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < P by positivity),
    log_le_sub_one_of_pos (show (0:ℝ) < d by positivity),
    mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg d (α := ℝ)),
    mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg P (α := ℝ))]

lemma arch_le (h : Sizes d c) (hp : 0 < P) {N l a : ℕ}
    (ha : a ≤ d^2) (hl : 4 ≤ l) (hn : (↑(N+1:ℕ):ℝ) ≤ 2.71^l) :
    arch (d^2) (7000*d*P) (N*d^3*a) ≤ (2 + 7000 * (1+(l:ℝ))) * d^2*P := by
  have hd : (2:ℝ) ≤ d := by exact_mod_cast h.two
  have hd' : (1:ℝ) ≤ d := by linarith
  have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
  have h1 : log (1 + (N:ℝ)) ≤ l := by
    simpa [add_comm] using Five.log_num (N+1) l hn (by omega)
  have h2 : log (1 + (N:ℝ)*d^3*a/d^2) ≤ (l:ℝ) + 3*((d:ℝ)-1) := by
    have ha' : (a:ℝ) ≤ d^2 := by exact_mod_cast ha
    have hh : 1 + (N:ℝ)*d^3*a/d^2 ≤ (1+N)*d^3 := by
      rw [add_mul,one_mul]
      exact add_le_add (one_le_pow₀ hd') ((div_le_iff₀ (by positivity)).mpr
        (mul_le_mul_of_nonneg_left ha' (by positivity)))
    refine (log_le_log (by positivity) hh).trans ?_
    rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat]
    exact add_le_add h1 (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) (by norm_num))
  have hl' : (4:ℝ) ≤ l := by exact_mod_cast hl
  have h3 : 1 + log (1 + (N:ℝ)*d^3*a/d^2) ≤ (1+(l:ℝ))*d := by nlinarith
  unfold arch
  push_cast
  have h4 := one_le_pow₀ (n := 2) hd'
  linarith only [h4,mul_le_mul_of_nonneg_left hP (sq_nonneg (d:ℝ)),
    mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (d:ℝ)*P)]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair

-- StretchRate

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair
open NumberField Height Real Finset Feldman PrincipalPair
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r d c : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ}

lemma rate_le (h : Sizes d c) (hp : 0 < P) (hd : Module.finrank ℚ K = d)
    (hρ : 1 ≤ ρ) (hz : (Z:ℝ) ≤ 220001*ρ*P*d^2)
    (hb : (c:ℝ)*boxCost u L 0 ≤ 3*ρ*P) {N l a b : ℕ}
    (ha : a ≤ d^2) (hb' : 1 ≤ b) (hab : a ≤ b*c)
    (hl : 4 ≤ l) (hn : (↑(N+1:ℕ):ℝ) ≤ 2.71^l) (m : ℕ) :
    rate 1 u L (562500*(d*c)^2*P) (d^2) (7000*d*P) Z (m*P) (N*d^3*a) (115*ρ*d^2) ≤
      size m N l * (ρ*P*d^3*b) := by
  have hd' := h.two
  have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
  have h1 := arch_le h hp ha hl hn
  have h2 := support h hp
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have h3 : 1 ≤ (d:ℝ)^2*P := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) hP
  have h4 : (b:ℝ) ≥ 1 := by exact_mod_cast hb'
  have h5 : 0 ≤ boxCost u L 0 := boxCost_nonneg _ _ _
  have hbox : (N:ℝ)*d^3*a*boxCost u L 0 ≤ N*3*(ρ*P*d^3*b) := by
    have hle := mul_le_mul_of_nonneg_right (show (a:ℝ) ≤ b*(c:ℝ) by exact_mod_cast hab) h5
    rw [mul_assoc] at hle
    have he := hle.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg b))
    linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (N:ℝ)*d^3)]
  let x := (log (562500*(d*c)^2*P*(7000*d*P+1):ℕ) + 1 +
    (Z*log 2 + (1 + arch (d^2) (7000*d*P) (N*d^3*a) + (↑(m*P:ℕ):ℝ)*(6*↑(d^2:ℕ))) +
      (↑(m*P:ℕ):ℝ)*(115*ρ*d^2)))
  let y : ℝ := 35 + 220001 * 0.694 + 7000 * (1+(l:ℝ)) + m*121
  have hx : x ≤ y*(ρ*P*d^2) := by
    have hh := le_mul_of_one_le_left (show 0 ≤ (P:ℝ)*d^2 by positivity) hρ
    unfold x y
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h2 ⊢
    linarith only [h1,h2,h3,hh,hz,
      mul_le_mul_of_nonneg_left (show log 2 ≤ 0.694 by linarith [log_two_lt_d9]) (Nat.cast_nonneg Z (α := ℝ)),
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg m (α := ℝ)),
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg l (α := ℝ))]
  have hy : 0 ≤ y := by unfold y;positivity
  rw [rate,hd,one_mul]
  change (d:ℝ)*x + (↑(N*d^3*a:ℕ):ℝ)*boxCost u L 0 ≤ (y+N*3)*(ρ*P*d^3*b)
  rw [add_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  refine add_le_add ?_ hbox
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  rw [← mul_assoc y _ (b:ℝ)]
  exact le_trans (le_of_eq (by ring)) (le_mul_of_one_le_right (by positivity) h4)
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair

-- StretchCount

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair
open NumberField Height Real Finset Feldman PrincipalPair
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r d c : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ}

lemma count (h : Sizes d c) (hp : 0 < P) (hd : Module.finrank ℚ K = d)
    (hρ : 1 ≤ ρ) (hz : (Z:ℝ) ≤ 220001*ρ*P*d^2) (hz' : 220000*ρ*P*d^2 ≤ (Z:ℝ))
    (hb : (c:ℝ)*boxCost u L 0 ≤ 3*ρ*P) :
    let A := rate 1 u L (562500*(d*c)^2*P) (d^2) (7000*d*P) Z (900*P) (stretch d c 0) (115*ρ*d^2)
    2 * (log 5 + 2*A) * (stretch d c 0 * (900*P + 2).choose 2:ℕ) <
      (Z:ℝ) * log 2 * (562500*(d*c)^2*P*(7000*d*P):ℕ) := by
  intro A
  have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
  have hd0 := h.two
  have hc := h.pos
  have hd1 : 1 ≤ d := by omega
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have h1 : log 5 + 2*A ≤ 660000 * (ρ*P*d^3) := by
    have hx := rate_le h hp hd hρ hz hb (N := 1100) (l := 8) (a := 1) (b := 1)
      (Nat.one_le_pow _ _ hd1) le_rfl (by omega) (by decide) (by norm_num) 900
    change A ≤ _ at hx
    norm_num [size] at hx
    linarith only [hx,Five.log5.2,
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hρ hP) (one_le_pow₀ (n := 3) hd')]
  have h2 : (↑(stretch d c 0 * (900*P+2).choose 2:ℕ):ℝ) ≤ 550*(902*(P:ℝ))^2*d^3 := by
    have h' := Nat.cast_le (α := ℝ) |>.mpr (Five.choose_upper P hp)
    simp [stretch,nodes,factor] at h' ⊢
    linarith only [mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (d:ℝ)^3)]
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2))
    h2 (by positivity) (by positivity)) ?_
  have h3 := mul_le_mul hz' (show 0.693 ≤ log 2 by linarith [log_two_gt_d9])
    (by norm_num) (Nat.cast_nonneg Z)
  push_cast
  have h4 : (d:ℝ) ≤ c^2 := by exact_mod_cast h.lo
  linarith only [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (P:ℝ)^2*d^3*c^2),
    mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ ρ*(P:ℝ)^3*d^5),
    show 0 < ρ*(P:ℝ)^3*d^6 by positivity]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair

-- StretchStep

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair
open NumberField Height Real Finset Feldman PrincipalPair
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r d c : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ}

lemma sharp_limits (i : ℕ) (hi : i < 5) :
    let S := size (mult (i+1)) (nodes (i+1)) (logCeil i)
    (↑(nodes (i+1)+1:ℕ):ℝ) ≤ 2.71^(logCeil i) ∧
    S + 7000 * 0.79 + 7000 * 0.82 < nodes i * ((mult i:ℝ) - mult (i+1)) * 0.79 ∧
    S + 7000 * 0.79 + (1 + 2 * nodes i * ((mult i:ℝ)+1)) * 0.79 ≤ 500000000 := by
  interval_cases i <;> norm_num [size,mult,nodes,logCeil]

lemma step (h : Sizes d c) (hp : 0 < P) (hd : Module.finrank ℚ K = d)
    (hρ : 1 ≤ ρ) (hz : (Z:ℝ) ≤ 220001*ρ*P*d^2)
    (hb : (c:ℝ)*boxCost u L 0 ≤ 3*ρ*P) (hq : log (normQ v) = 1.58*ρ)
    (hl : loss v p ≤ 0.79*ρ) (i : ℕ) (hi : i < 5) :
    let A := rate 1 u L (562500*(d*c)^2*P) (d^2) (7000*d*P) Z (mult (i+1)*P)
      (stretch d c (i+1)) (115*ρ*d^2) + (↑(7000*d*P:ℕ):ℝ) * loss v p
    A + (↑(7000*d*P:ℕ):ℝ) * (log (normQ v)/2) <
      (stretch d c i * (mult i*P+1-mult (i+1)*P):ℕ) * (log (normQ v)/2) ∧
    A + errorCost v p (stretch d c i) (mult i*P+1) ≤ 500000000 * (ρ*P*d^3*c) := by
  intro A
  obtain ⟨h0,h1,h2⟩ := sharp_limits i hi
  obtain ⟨hf,hc,hab,_,ha⟩ := factor_bounds h hi
  have hr := rate_le h hp hd hρ hz hb ha hf hab
    (show 4 ≤ logCeil i by interval_cases i <;> decide) h0 (mult (i+1))
  let T := ρ*P*d^3*factor c i
  have hd0 := h.two
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
  have hF : (1:ℝ) ≤ factor c i := by exact_mod_cast hf
  have ht : 0 < T := by unfold T;positivity
  have ht' : ρ*P*d ≤ T :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hd1 (by decide : (3:ℕ) ≠ 0)) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) hF)
  have ha' : A ≤ (size (mult (i+1)) (nodes (i+1)) (logCeil i) + 7000 * 0.79)*T := by
    unfold A stretch
    push_cast
    unfold T at ht' ⊢
    push_cast at hr
    linarith only [hr,ht',mul_le_mul_of_nonneg_left hl (show 0 ≤ (d:ℝ)*P by positivity)]
  constructor
  · have hh : (↑(mult i*P:ℕ):ℝ) ≤ (↑(mult i*P+1-mult (i+1)*P):ℕ) +
        (↑(mult (i+1)*P:ℕ):ℝ) := by
      exact_mod_cast (show mult i*P ≤ mult i*P+1-mult (i+1)*P+mult (i+1)*P by omega)
    rw [hq]
    unfold stretch
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hh ⊢
    unfold T at *
    linarith only [ha',mul_lt_mul_of_pos_right h1 ht,ht',ht,
      mul_le_mul_of_nonneg_left hh (show 0 ≤ (nodes i:ℝ)*ρ*d^3*factor c i by positivity)]
  · have he : errorCost v p (stretch d c i) (mult i*P+1) ≤
        (1+2*(nodes i:ℝ)*(mult i+1:ℝ))*0.79*T := by
      unfold errorCost stretch
      refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
      push_cast
      have hsmall : ρ ≤ T := (le_mul_of_one_le_right (by positivity) hP).trans
        ((le_mul_of_one_le_right (by positivity) hd1).trans ht')
      unfold T at hsmall ⊢
      linarith only [hsmall,mul_le_mul_of_nonneg_left hP
        (show 0 ≤ (nodes i:ℝ)*ρ*d^3*factor c i by positivity)]
    have ht'' : T ≤ ρ*P*d^3*c := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by positivity)
    linarith only [ha',he,mul_le_mul_of_nonneg_right h2 ht.le,ht'']
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair

-- StretchPlan

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair
open NumberField Height Real Finset Feldman PrincipalPair
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r d c : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ}

lemma residue_loss (hd : Module.finrank ℚ K = d) (h0 : 0 < d)
    (he : log (normQ v) = 1.58*ρ) (hp : 2*d+1 < p) (hq : p ≤ normQ v) :
    loss v p ≤ 0.79*ρ := by
  have hp' : 0 < p := by omega
  have hρ := logQ_pos v
  rw [he] at hρ
  have hn := nat_local v hp'.ne'
  have hl := log_le_log (show 0 < (p:ℝ) by positivity) (Nat.cast_le (α := ℝ) |>.mpr hq)
  rw [he] at hl
  rw [hd] at hn
  have h1 : 2*(d:ℝ) ≤ ↑(p-1:ℕ) := by exact_mod_cast (show 2*d ≤ p-1 by omega)
  rw [loss,div_le_iff₀ (by exact_mod_cast (show 0 < p-1 by omega))]
  linarith only [hn,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg d (α := ℝ)),
    mul_le_mul_of_nonneg_right h1 (show 0 ≤ ρ by linarith),mul_nonneg (Nat.cast_nonneg d (α := ℝ)) (show 0 ≤ ρ by linarith)]

theorem lower (h : LocalForm (s := 3) v u t B p 0) (hs : Sizes d c)
    (hd : Module.finrank ℚ K = d) (hp' : 2*d+1 < p) (hv : ∀ i, v (1-u i) < 1)
    (hρ : 1 ≤ ρ) (he : log (normQ v) = 1.58*ρ)
    (hp : 0 < P) (hl : ∀ i, 1 ≤ L i) (hf : ∀ i, L i ≤ 750*(d*c)*P)
    (hvol : ∏ i, L i = 562500*(d*c)^2*P) (hb : (c:ℝ)*boxCost u L 0 ≤ 3*ρ*P)
    (hw : ∃ i, L i < (t i).natAbs) :
    exp (-((1 + log (2*B*(750*(d:ℝ)*c*P)) / (115*ρ*d^2))*(500000000*(ρ*P*d^3*c)))) ≤
      ‖form v p 0 u t‖ := by
  have hd0 := hs.two
  have hc0 := hs.pos
  have hpq := h.config.le
  have hq : 5 ≤ normQ v := by omega
  have hlo := residue_loss hd (by omega) he hp' hpq
  have hfac : (normQ v).minFac = p := by
    obtain ⟨f,hf,he⟩ := h.norm
    rw [he,h.prime.pow_minFac hf.ne']
  let Z := ⌈220000*ρ*P*d^2⌉₊
  have hz' : 220000*ρ*P*d^2 ≤ (Z:ℝ) := Nat.le_ceil _
  have hz : (Z:ℝ) ≤ 220001*ρ*P*d^2 := by
    have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 220000*ρ*P*d^2 by positivity),
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hρ hP) (one_le_pow₀ (n := 2) hd1)]
  have hc : Capacity v u L (562500*(d*c)^2*P) := Or.inr ⟨hv,hvol ▸
    prod_le_prod (s := univ) (fun i _ ↦ Nat.le_succ (L i))⟩
  have hfull : (2:ℕ).factorial * ∏ i, L i ≤ 6160000*d^3*c^2 * (91*P+1).choose 1 := by
    rw [hvol,Nat.choose_one_right]
    norm_num [Nat.factorial]
    linarith only [Nat.mul_le_mul_left (d^2*c^2*P) (by omega : 1 ≤ d),
      show 0 < d^3*c^2*P by positivity,show 0 < d^3*c^2 by positivity]
  let Q : LinearPlan (s := 3) v u (500000000*(ρ*P*d^3*c)) p 0 :=
    ⟨L,562500*(d*c)^2*P,by positivity,hc,750*d*c*P,by exact_mod_cast
      (show 1 ≤ 750*d*c*P from Nat.succ_le_of_lt (by positivity)),
      fun i ↦ by exact_mod_cast (show L i ≤ 750*d*c*P by rw [mul_assoc 750];exact hf i),
      7000*d*P,d^2,Nat.succ_le_of_lt (by positivity),115*ρ*d^2,by positivity,Z,900*P,5,
      stretch d c,fun i ↦ mult i*P+1,rfl,by rw [pow_zero]; exact count hs hp hd hρ hz hz' hb,
      fun i hi ↦ by
        rw [pow_zero,Nat.add_sub_cancel,gain_large hq (Or.inr (by omega))]
        exact step hs hp hd hρ hz hb he hlo i hi,fun _ ↦ 6160000*d^3*c^2,fun _ ↦ 91*P,
      schedule hs hp hl hf hvol,hfull⟩
  refine h.linear_pair rfl Q (by positivity) ?_
  obtain ⟨i,hi⟩ := hw
  refine ⟨i,hi.trans_le (Nat.le_mul_of_pos_left _ (show 0 < 6160000*d^3*c^2 by positivity)),?_⟩
  change 2 * (7000*d*P*L i) < 6160000*d^3*c^2 * (91*P+1) * (t i).natAbs
  rw [← mul_assoc]
  refine (Nat.mul_lt_mul_of_pos_left hi (by positivity : 0 < 2*(7000*d*P))).trans_le
    (Nat.mul_le_mul_right _ ?_)
  have hh : d ≤ d^3*c^2 := (Nat.le_self_pow (by decide : 3 ≠ 0) d).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  linarith only [Nat.mul_le_mul_right P hh,show 0 < d^3*c^2*P by positivity,
    show 0 < d^3*c^2 by positivity]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair

-- StretchBox

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair
open NumberField Height Real Finset Feldman PrincipalPair
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r d c : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ}

lemma weight (h : LocalForm (s := 3) v u t B p 0) (hs : Sizes d c)
    (hd : Module.finrank ℚ K = d) (hv : ∀ i, v (1-u i) < 1)
    (hρ : 1 ≤ ρ) (he : log (normQ v) = 1.58*ρ) (i : Fin 2) :
    let H := logHeight₁ (u i)
    let a := ⌈500*d*c^2*H/ρ⌉₊
    0 < a ∧ 500*d*c^2*H ≤ ρ*a ∧ ρ*a ≤ 537*d*c^2*H := by
  intro H a
  have hn : 1-u i ≠ 0 := sub_ne_zero.mpr (by simpa using
    (h.indep.not_root i 1 (by decide)).symm)
  have hh := (discrete v hn (hv i)).trans ((liouville v hn).trans (logHeight₁_sub_le _ _))
  rw [he,totalWeight_eq_finrank,hd,logHeight₁_one] at hh
  have hd0 := hs.two
  have hc := hs.pos
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hc1 : (d:ℝ) ≤ c^2 := by exact_mod_cast hs.lo
  have hv' := height_floor _ (h.nonzero i) (h.indep.not_root i)
  rw [hd,div_le_iff₀ (by positivity)] at hv'
  have hH : 0 < H := Short.ht_pos h.nonzero h.indep i
  have h1 : (d:ℝ) ≤ 36*d*c^2*H := by
    exact hc1.trans (by unfold H; linarith only [mul_le_mul_of_nonneg_left hv' (sq_nonneg (c:ℝ))])
  have h2 : H ≤ (d:ℝ)*c^2*H := le_mul_of_one_le_left hH.le
    (one_le_mul_of_one_le_of_one_le hd1 (hd1.trans hc1))
  have h3 : ρ ≤ 37*d*c^2*H := by
    change _ ≤ _ * _ + 0 + H at hh
    linarith [mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9])
      (Nat.cast_nonneg d (α := ℝ))]
  have h0 : 0 < ρ := by linarith
  have hp : 0 < 500*d*c^2*H/ρ := by positivity
  refine ⟨Nat.ceil_pos.mpr hp,?_,?_⟩
  · rw [mul_comm ρ]; exact (div_le_iff₀ h0).mp (Nat.le_ceil _)
  · have h4 := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one hp.le) h0
    rw [mul_add,mul_div_cancel₀ _ h0.ne'] at h4
    unfold a
    linarith only [h4,h3]

lemma wide (h : LocalForm (s := 3) v u t B p 0) (hs : Sizes d c)
    (hd : Module.finrank ℚ K = d) (hp : 0 < P) (hρ : 1 ≤ ρ)
    (hb : (c:ℝ)*boxCost u L 0 ≤ 3*ρ*P)
    (hP : ρ^2*P ≤ 300000 * d^2 * (c:ℝ)^4 * ∏ i, logHeight₁ (u i)) :
    ∃ i, L i < (t i).natAbs := by
  by_contra! hn
  have hu : logHeight₁ (∏ i, u i ^ t i) ≤ boxCost u L 0 := by
    refine (logHeight₁_prod_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
    simp only [logHeight₁_zpow,Pi.zero_apply,Nat.cast_zero,add_zero]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn i)) (zero_le_logHeight₁ _)
  have h1 := h.height
  rw [hd] at h1
  have hd0 := hs.two
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hs.pos
  have h2 : (1:ℝ) ≤ P := by exact_mod_cast hp
  let V := ∏ i, logHeight₁ (u i)
  have h3 : ((d:ℝ)^2*c^4) ≤ (d:ℝ)^8 := by
    have hc : (c:ℝ) ≤ d := by exact_mod_cast hs.le
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 4) (sq_nonneg _)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hd1 (by decide)
  have h4 : scale 3 d V = 25769803776 * (d:ℝ)^8 * V := by
    norm_num [scale,window,N,UnitFiniteProductEstimate.P]
    field_simp
    <;> ring
  rw [h4] at h1
  change ρ^2*P ≤ 300000 * d^2 * (c:ℝ)^4 * V at hP
  have h5 : 0 ≤ V := prod_nonneg (fun i _ ↦ zero_le_logHeight₁ _)
  linarith only [hP,h1,hu,hb,le_mul_of_one_le_left (boxCost_nonneg u L 0) hc1,
    mul_le_mul_of_nonneg_right h3 h5,one_le_mul_of_one_le_of_one_le hρ h2,
    mul_le_mul_of_nonneg_right (le_self_pow₀ hρ (by decide : (2:ℕ) ≠ 0)) (Nat.cast_nonneg P)]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair

-- StretchLower

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair
open NumberField Height Real Finset Feldman PrincipalPair
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r d c : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ}

theorem local_lower (h : LocalForm (s := 3) v u t B p 0) (hs : Sizes d c)
    (hd : Module.finrank ℚ K = d) (hp' : 2*d+1 < p) (hv : ∀ i, v (1-u i) < 1)
    (hρ : 1 ≤ ρ) (he : log (normQ v) = 1.58*ρ) :
    ∃ P : ℕ, 0 < P ∧ ρ^2*P ≤ 300000*d^2*(c:ℝ)^4 * ∏ i, logHeight₁ (u i) ∧
      exp (-((1 + log (2*B*(750*(d:ℝ)*c*P)) / (115*ρ*d^2))*(500000000*(ρ*P*d^3*c)))) ≤
        ‖form v p 0 u t‖ := by
  let a := fun i ↦ ⌈500*d*c^2*logHeight₁ (u i)/ρ⌉₊
  let L : Fin 2 → ℕ := ![750*(d*c)*a 1,750*(d*c)*a 0]
  let P := a 0 * a 1
  have hW (i) : 0 < a i ∧ 500*d*c^2*logHeight₁ (u i) ≤ ρ*a i ∧
      ρ*a i ≤ 537*d*c^2*logHeight₁ (u i) := weight h hs hd hv hρ he i
  have hp : 0 < P := Nat.mul_pos (hW _).1 (hW _).1
  have hd0 := hs.two
  have hc0 := hs.pos
  have hP : ρ^2*P ≤ 300000*d^2*(c:ℝ)^4 * ∏ i, logHeight₁ (u i) := by
    unfold P
    rw [Nat.cast_mul,Fin.prod_univ_two]
    have h0 := zero_le_logHeight₁ (u 0)
    have h1 := zero_le_logHeight₁ (u 1)
    have hx := mul_le_mul (hW 0).2.2 (hW 1).2.2 (by positivity) (by positivity)
    linarith only [hx,show 0 ≤ (d:ℝ)^2*c^4*logHeight₁ (u 0)*logHeight₁ (u 1) by positivity]
  have hl (i) : 1 ≤ L i := by
    have h0 := (hW 0).1
    have h1 := (hW 1).1
    apply Nat.succ_le_of_lt
    fin_cases i
    · exact Nat.mul_pos (by positivity : 0 < 750*(d*c)) h1
    · exact Nat.mul_pos (by positivity : 0 < 750*(d*c)) h0
  have hf (i) : L i ≤ 750*(d*c)*P := by
    fin_cases i
    · exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (hW 0).1)
    · exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (hW 1).1)
  have hvol : ∏ i, L i = 562500*(d*c)^2*P := by
    simp [Fin.prod_univ_two,L,P]
    ring
  have hb : (c:ℝ)*boxCost u L 0 ≤ 3*ρ*P := by
    simp [boxCost,Fin.sum_univ_two,L,P]
    linarith only [mul_le_mul_of_nonneg_left (hW 0).2.1 (Nat.cast_nonneg (a 1) (α := ℝ)),
      mul_le_mul_of_nonneg_left (hW 1).2.1 (Nat.cast_nonneg (a 0) (α := ℝ))]
  exact ⟨P,hp,hP,lower h hs hd hp' hv hρ he hp hl hf hvol hb (wide h hs hd hp hρ hb hP)⟩
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair

-- StretchConstants

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair
open Real
noncomputable section
variable {q d c : ℕ} {B V R δ ρ : ℝ}

lemma A_bound (hd : 2 ≤ d) : 110000000000000*(d:ℝ)^8 ≤ A 3 d := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 2*log 2 ≤ log (2*(d:ℝ)) := by
    rw [two_mul,← log_mul (by norm_num) (by norm_num)]
    exact log_le_log (by norm_num) (by linarith)
  have h3 : log 6 ≤ log (6*(d:ℝ)) := log_le_log (by norm_num) (by linarith)
  have h := PrincipalPair.A_three
  norm_num [A] at h ⊢
  rw [mul_pow (16*exp 1)]
  calc
    _ ≤ (16*exp 1)^8 * (d:ℝ)^8 * 3 * sqrt 3 * log 6 * (2 * log 2) := by
      linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (d:ℝ)^8 by positivity)]
    _ ≤ _ := by
      have := log_pos (by norm_num : (1:ℝ) < 2)
      have := log_pos (by norm_num : (1:ℝ) < 6)
      have := log_pos (by linarith : (1:ℝ) < 6*d)
      gcongr

lemma main_log (hd : 2 ≤ d) (hq : 5 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hV : 0 < V)
    (hR : R = 2000000*q*d^3*V) :
    76 + log R + log q + 4*log d ≤ log (M 3 d q * P 3 d V / δ) := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hr : 0 < R := by rw [hR];positivity
  have he : exp 92 * R * q * d^4 / 2000000 ≤ M 3 d q * P 3 d V / δ := by
    rw [le_div_iff₀ hδ,hR]
    norm_num [M,P]
    have hh : 1/2*((q:ℝ)^2) ≤ log (2*(d:ℝ)) * (q:ℝ)^4 :=
      mul_le_mul (log2d (by omega)) (pow_le_pow_right₀ hq' (by decide)) (by positivity)
        (by linarith [log2d (show 0 < d by omega)])
    field_simp
    rw [mul_comm (d:ℝ) 2]
    have hh₁ := log2d (show 0 < d by omega)
    nlinarith [one_le_pow₀ (n := 2) hq']
  apply le_trans _ (log_le_log (by positivity) he)
  rw [log_div (by positivity) (by norm_num),log_mul (by positivity) (by positivity),log_pow,
    log_mul (by positivity) (by positivity),log_mul (by positivity) hr.ne',log_exp]
  have hh := Five.log_num 2000000 16 (by norm_num) (by decide)
  push_cast at *
  linarith

lemma cp (hd : 2 ≤ d) (hq : 5 ≤ q) (hV : 0 < V) (hR : R = 2000000*q*d^3*V)
    (hρ : 1 ≤ ρ) (he : log q = 1.58*ρ) :
    32000000 * ((d:ℝ)^6*(R/ρ)) ≤ C 3 d q * P 3 d V := by
  norm_num [P,C]
  rw [he,hR]
  field_simp
  linarith only [A_bound hd,show 0 ≤ (d:ℝ)^8 by positivity]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair

-- StretchBudget

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair
open Real
noncomputable section
variable {q d c : ℕ} {B V R δ ρ : ℝ}

def target (d : ℕ) (B R ρ : ℝ) :=
  100000*(d:ℝ)^6*R + (1+(9+log B+2*log R+4*log d)/460)*(1000000000*(d^6*(R/ρ)))

theorem budget (hd : 2 ≤ d) (hq : 5 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hB : 1 ≤ B) (hV : 0 < V) (hR : R = 2000000*q*d^3*V)
    (hρ : 1 ≤ ρ) (he : log q = 1.58*ρ) (hR' : 1 ≤ R/ρ) :
    target d B R ρ + d * log (B*R) ≤ U 3 d q V B δ := by
  have hp : 0 < P 3 d V := by unfold P;positivity
  have hd' : 0 < d := by omega
  have hq' : 1 < q := by omega
  have hρ' : 0 < ρ := by linarith
  have hr : 1 ≤ R := by linarith [(le_div_iff₀ hρ').mp hR']
  have hb := logB_le (by decide : 2 ≤ 3) hd' hq' hB hδ hp
  have hm : C 3 d q * P 3 d V * (76+log R+log q+4*log d) ≤ U 3 d q V B δ := by
    rw [U,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      ((main_log hd hq hδ hδ' hV hR).trans (le_max_right _ _)) hp.le).trans
      (le_max_left _ _)) (C_pos (by decide) hd' hq').le
  have hc := cp hd hq hV hR hρ he
  have hl := log_nonneg hB
  have hl' := log_nonneg hr
  have hd₀ := log_natCast_nonneg d
  have hq₀ := log_natCast_nonneg q
  let T := (d:ℝ)^6*(R/ρ)
  have ht : (d:ℝ) ≤ T := (le_self_pow₀ (by exact_mod_cast hd' : (1:ℝ) ≤ d)
    (by decide : (6:ℕ) ≠ 0)).trans (le_mul_of_one_le_right (by positivity) hR')
  have ht' : 0 ≤ T := (Nat.cast_nonneg _).trans ht
  have h1 := (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1 + log B)).trans hb
  have h2 := (mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ 76 + log R + log q + 4 * log d)).trans hm
  have h3 : T * log q = 1.58*d^6*R := by unfold T;rw [he];field_simp
  rw [log_mul (by positivity) (by positivity)]
  unfold target
  unfold T at *
  linarith only [h1,h2,h3,ht',show 0 ≤ (d:ℝ)^6*R by positivity,
    mul_le_mul_of_nonneg_right ht hl,mul_le_mul_of_nonneg_right ht hl',
    mul_nonneg ht' hl,mul_nonneg ht' hl',mul_nonneg ht' hd₀]

lemma plan_cost {L : ℝ} {P : ℕ} (hs : Sizes d c) (hP : 0 < P)
    (hρ : 1 ≤ ρ) (hR : ρ^2*P*d ≤ (c:ℝ)^4*R) (hL : 1 ≤ L) (hb : L ≤ B*R)
    (hB : 1 ≤ B) (hr : 1 ≤ R) :
    (1 + log (2*L*(750*(d:ℝ)*c*P))/(115*ρ*d^2))*(500000000*(ρ*P*d^3*c)) ≤
      target d B R ρ := by
  have hd := hs.two
  have hc := hs.pos
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have h1 : ρ^2*P*d*c ≤ 2*(d:ℝ)^4*R := by
    rw [mul_right_comm _ (d:ℝ)]
    linarith only [mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg c (α := ℝ)),
      mul_le_mul_of_nonneg_right hs.fifth (by positivity : 0 ≤ R)]
  have h2 : 500000000*(ρ*P*d^3*c) ≤ 1000000000*((d:ℝ)^6*(R/ρ)) := by
    rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (d:ℝ))]
  have h3 : 750*(d:ℝ)*c*P ≤ 1500*d^4*R := by
    have hl := one_le_pow₀ (n := 2) hρ
    linarith only [h1,mul_le_mul_of_nonneg_right hl (by positivity : (0:ℝ) ≤ (P:ℝ)*d*c)]
  have hh : log (2*L*(750*(d:ℝ)*c*P)) ≤ 9 + log B + 2*log R+4*log d := by
    have h4 : 2*L*(750*(d:ℝ)*c*P) ≤ 3000*B*R^2*d^4 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)) h3
        (by positivity) (by positivity)).trans_eq (by ring)
    refine (log_le_log (by positivity) h4).trans ?_
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_pow,log_pow]
    have hv := Five.log_num 3000 9 (by norm_num) (by decide)
    push_cast at hv ⊢
    linarith
  have hl := log_nonneg hB
  have hl' := log_nonneg hr
  have hdl := log_natCast_nonneg d
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  refine mul_le_mul (add_le_add le_rfl (div_le_div₀ (by positivity) hh (by norm_num) ?_))
    h2 (by positivity) (by positivity)
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd4 : (4:ℝ) ≤ (d:ℝ)^2 := by nlinarith
  linarith [le_mul_of_one_le_left (sq_nonneg (d:ℝ)) hρ]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair

-- StretchPrimitive

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair
open NumberField Height Real Finset Feldman PrincipalPair
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r d c : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ}

lemma deep {x : K} (hd : Module.finrank ℚ K = d) (hp : 2*d+1 < p) (hpq : p ≤ normQ v)
    (hx : 1-x ≠ 0) (hh : v (1-x) < 1) : v (1-x)^(p-1) < v (p:K) := by
  have hd0 : 0 < d := hd ▸ Module.finrank_pos (R := ℚ) (M := K)
  have hp' : 0 < p := by omega
  have ha : 0 < v (1-x) := FinitePlace.pos_iff.mpr hx
  have hb : 0 < v (p:K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hp'.ne')
  rw [← log_lt_log_iff (by positivity) hb,log_pow]
  have hn := nat_local v hp'.ne'
  rw [hd] at hn
  have hl := discrete v hx hh
  have h1 : (d:ℝ) < ↑(p-1:ℕ) := by exact_mod_cast (show d < p-1 by omega)
  have h2 := log_le_log (show 0 < (p:ℝ) by positivity) (Nat.cast_le (α := ℝ) |>.mpr hpq)
  linarith only [hn,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d),
    mul_lt_mul_of_pos_right h1 (logQ_pos v),mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (p-1))]

lemma scale_small (hu : ∀ i, u i ≠ 0) (hi : Independent u)
    (h : ∀ i, |(t i:ℝ)| ≤ window 3 (Module.finrank ℚ K)) :
    1 + logHeight₁ (∏ i, u i ^ t i) ≤ scale 3 (Module.finrank ℚ K) (∏ i, logHeight₁ (u i)) := by
  have hh := monomial_height u t h
  obtain ⟨hw,_,hs⟩ := prod_control (s := 3) hu hi
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hl := window_ge 3 hd
  have hx := mul_le_mul_of_nonneg_left hs (zero_le_one.trans hl)
  change _ ≤ window 3 (Module.finrank ℚ K) * ((2:ℕ) * _) at hx
  rw [scale]
  push_cast at hx ⊢
  linarith only [hh,hx,one_le_mul_of_one_le_of_one_le hl hw]

lemma primitive {R : ℝ} (hs : Sizes d c) (hd : Module.finrank ℚ K = d)
    (hp : 2*d+1 < p) (hp' : p.Prime) (hvp : v (p:K) < 1)
    (hnorm : ∃ f : ℕ, 0 < f ∧ normQ v = p^f)
    (hρ : 1 ≤ ρ) (he : log (normQ v) = 1.58*ρ)
    (hB : 1 ≤ B) (hR : 1 ≤ R) (hu : ∀ i, u i ≠ 0) (hi : Independent u)
    (hv : ∀ i, v (1-u i) < 1) (ht : Primitive t) (hb : ∀ i, |(t i:ℝ)| ≤ B*R)
    (hV : 500000 * (d:ℝ)^3 * ∏ i, logHeight₁ (u i) ≤ R) :
    -log (v (1-∏ i, u i ^ t i)) ≤ target d B R ρ := by
  let x := ∏ i, u i ^ t i
  let V := ∏ i, logHeight₁ (u i)
  have hn := monomial_not_root hi ht.ne
  have hx : 1-x ≠ 0 := sub_ne_zero.mpr (by simpa [x] using (hn 1 (by decide)).symm)
  have ha : v (1-x) < 1 := principal_prod v _ (fun i ↦ PrincipalPair.principal_int (hv i) (t i)) univ
  have hunit := unit_of_close v ha
  have hd0 := hs.two
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hV' : 0 ≤ V := prod_nonneg (fun i _ ↦ zero_le_logHeight₁ _)
  change 500000 * (d:ℝ)^3 * V ≤ R at hV
  by_cases hlow : 1 + logHeight₁ x ≤ scale 3 (Module.finrank ℚ K) V
  · have hh := (liouville v hx).trans (logHeight₁_sub_le _ _)
    rw [totalWeight_eq_finrank,hd,logHeight₁_one] at hh
    rw [hd] at hlow
    have h4 : scale 3 d V = 25769803776 * (d:ℝ)^8 * V := by
      norm_num [scale,window,N,UnitFiniteProductEstimate.P]
      field_simp
      <;> ring
    rw [h4] at hlow
    unfold target
    refine le_trans hh (le_add_of_le_of_nonneg ?_ ?_)
    · have h5 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd1 (by decide : 5 ≤ 6)) (by positivity : 0 ≤ R)
      have h6 : (d:ℝ) ≤ (d:ℝ)^6 * R := (le_self_pow₀ hd1 (by decide : (6:ℕ) ≠ 0)).trans
        (le_mul_of_one_le_right (by positivity) hR)
      linarith only [hlow,h5,h6,mul_le_mul_of_nonneg_left hV (show 0 ≤ (d:ℝ)^5 by positivity),
        mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9]) (Nat.cast_nonneg d (α := ℝ)),
        show 0 < (d:ℝ)^6 * R by positivity]
    · have := log_nonneg hB
      have := log_nonneg hR
      have := log_nonneg hd1
      positivity
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i ↦ |(t i:ℝ)|) univ_nonempty
  let L := |(t j:ℝ)|
  have hm (i) : |(t i:ℝ)| ≤ L := hj i (mem_univ i)
  have hl : window 3 (Module.finrank ℚ K) < L := lt_of_not_ge
    (fun hh ↦ hlow (scale_small hu hi fun i ↦ (hm i).trans hh))
  have H : LocalForm (s := 3) v u t L p 0 :=
    ⟨by decide,hu,hi,ht,hm,⟨j,rfl⟩,hl,lt_of_not_ge hlow,hunit,
      fun _ i ↦ unit_of_close v (hv i),hp',hvp,hnorm,
      by rw [hd,pow_zero,one_mul];omega,by rw [hd,pow_zero,one_mul];omega,by rw [hd,pow_zero];omega⟩
  obtain ⟨P,hP,hP',hlo⟩ := local_lower H hs hd hp hv hρ he
  have hR' : ρ^2*P*d ≤ (c:ℝ)^4*R := by
    change ρ^2*P ≤ 300000 * d^2 * (c:ℝ)^4 * V at hP'
    linarith only [mul_le_mul_of_nonneg_right hP' (Nat.cast_nonneg d (α := ℝ)),
      mul_le_mul_of_nonneg_left hV (show 0 ≤ (c:ℝ)^4 by positivity),show 0 ≤ (c:ℝ)^4 * R by positivity]
  have h' := plan_cost hs hP hρ hR' ((window_ge 3 Module.finrank_pos).trans hl.le) (hb j) hB hR
  have hv' := Short.close_nat v hunit ((normQ v-1)*p^0)
  rw [H.form_eq] at hlo
  have hl' := (le_log_iff_exp_le (FinitePlace.pos_iff.mpr hx)).mpr (hlo.trans hv')
  exact (neg_le.mp hl').trans h'
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair

-- StretchPower

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair
open NumberField Height Real Finset Feldman PrincipalPair
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r d c : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ}
theorem power {R : ℝ} {z : K} {b : Fin 2 → ℤ}
    (hs : Sizes d c) (hd : Module.finrank ℚ K = d)
    (hp : 2*d+1 < p) (hp' : p.Prime) (hvp : v (p:K) < 1)
    (hnorm : ∃ f : ℕ, 0 < f ∧ normQ v = p^f)
    (hρ : 1 ≤ ρ) (he : log (normQ v) = 1.58*ρ)
    (hB : 1 ≤ B) (hR : 1 ≤ R) (hu : ∀ i, u i ≠ 0) (hi : Independent u)
    (hv : ∀ i, v (1-u i) < 1) (h0 : b ≠ 0) (hb : ∀ i, |(b i:ℝ)| ≤ B*R)
    (hV : 500000 * (d:ℝ)^3 * ∏ i, logHeight₁ (u i) ≤ R)
    (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1) (hy : 1-z*∏ i, u i ^ b i ≠ 0) :
    -log (v (1-z*∏ i, u i ^ b i)) ≤ target d B R ρ + d*log (B*R) := by
  obtain ⟨g,t,hg,hgB,ht,htB,hb'⟩ := primitive_factor hb h0
  rw [prod_factor _ hb',zpow_natCast] at hy ⊢
  let x := ∏ i, u i ^ t i
  refine le_trans ?_ (add_le_add (primitive hs hd hp hp' hvp hnorm hρ he hB hR hu hi hv ht htB hV) le_rfl)
  have hx : v (1-x) < 1 := principal_prod v _ (fun i ↦ PrincipalPair.principal_int (hv i) (t i)) univ
  have hx' : 1-x ≠ 0 := sub_ne_zero.mpr (by simpa [x] using
    (monomial_not_root hi ht.ne 1 (by decide)).symm)
  by_cases hnear : v (1-z*x^g) < 1
  swap
  · refine (neg_nonpos.mpr (log_nonneg (not_lt.mp hnear))).trans (add_nonneg ?_
      (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (one_le_mul_of_one_le_of_one_le hB hR))))
    exact neg_nonneg.mpr (log_nonpos (apply_nonneg v _) hx.le)
  obtain ⟨k,hk,hz⟩ := hz
  have hpq : p ≤ normQ v := by
    obtain ⟨f,hf,hq⟩ := hnorm
    rw [hq]
    exact Nat.le_self_pow hf.ne' _
  have hh := cancel_torsion v hp' hvp (m := 1) hk hz hnear (deep hd hp hpq hy hnear)
    (by rw [pow_one];exact hx) (by rw [pow_one];exact deep hd hp hpq hx' hx)
  rw [pow_one] at hh
  have ha := FinitePlace.pos_iff (w := v) |>.mpr hx'
  have hgp : 0 < v (g:K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hg.ne')
  have hl := log_le_log (mul_pos ha hgp) hh
  rw [log_mul ha.ne' hgp.ne'] at hl
  have hcost := nat_local v hg.ne_zero
  rw [hd] at hcost
  change -log (v (1-z*x^g)) ≤ -log (v (1-x)) + _
  linarith only [hl,hcost,mul_le_mul_of_nonneg_left (log_le_log (by positivity) hgB) (Nat.cast_nonneg d (α := ℝ))]
end

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargePair

-- LargeResidue

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {s : ℕ}
    {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K} {δ B : ℝ}
variable {p : ℕ}

theorem Violation.large_char (h : Violation v s u b z B δ)
    (hs : s = 3) (hp : 2*Module.finrank ℚ K+1 < p) (hp' : p.Prime) (hvp : v (p:K) < 1)
    (hnorm : ∃ f : ℕ, 0 < f ∧ normQ v = p^f) : False := by
  subst s
  let d := Module.finrank ℚ K
  have hd : 2 ≤ d := by
    have hd0 : 0 < d := Module.finrank_pos
    by_contra! he
    exact h.degree_one rfl (show d = 1 by omega)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  obtain ⟨m,hm⟩ := LargePair.sizes hd
  have hpq : p ≤ normQ v := by
    obtain ⟨f,hf,hq⟩ := hnorm
    rw [hq]
    exact Nat.le_self_pow hf.ne' _
  have hq : 5 ≤ normQ v := by change 2*d+1 < p at hp;omega
  let q := normQ v
  let V := ∏ i, logHeight₁ (u i)
  let R := 2000000*(q:ℝ)*d^3*V
  let ρ := log q / 1.58
  have hq' : (5:ℝ) ≤ q := by exact_mod_cast hq
  have hρ : 1 ≤ ρ := (le_div_iff₀ (by norm_num)).mpr (by
    linarith [Five.log5.1,log_le_log (by norm_num) hq'])
  have he : log q = 1.58*ρ := by unfold ρ;ring
  have hV : 0 < V := prod_pos (fun i _ ↦ ht_pos h.nonzero h.indep i)
  have hB := h.large
  have hq0 : 0 < q := by unfold q;omega
  have hρ0 : 0 < ρ := by linarith
  have hle : (↑(q-1:ℕ):ℝ) ≤ q := Nat.cast_le.mpr (Nat.sub_le _ _)
  obtain ⟨hw,hw',_⟩ := prod_control (s := 3) h.nonzero h.indep
  have hn : N 3 d * P 3 d V = 4096 * (d:ℝ)^2 * V := by
    norm_num [N,P]
    field_simp
    <;> ring
  rw [hn] at hw hw'
  have hR' : 1 ≤ R/ρ := by
    rw [le_div_iff₀ hρ0,one_mul]
    unfold R
    have htmp := mul_le_mul_of_nonneg_left (hw.trans (show 4096*(d:ℝ)^2*V ≤ 4096*(d:ℝ)^3*V from
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd1 (by decide))
        (by norm_num)) hV.le)) (Nat.cast_nonneg q (α := ℝ))
    linarith only [he,log_le_sub_one_of_pos (by positivity : 0 < (q:ℝ)),
      htmp,hq']
  have hR : 1 ≤ R := by linarith [(le_div_iff₀ hρ0).mp hR']
  obtain ⟨_,hb,hv⟩ := h.data
  have hu : ∀ i, v (u i) = 1 := by
    by_contra hn
    exact h.fail.not_ge (estimate_pair_nonunit (s := 3) (b := b) (z := z) v rfl hn
      h.nonzero h.indep h.root h.large h.bounded h.nz h.pos h.small)
  obtain ⟨w,c,Δ,hclose,hr⟩ := principal_reduce (n := 2) (t := b) (X := B*(4096*d^2*V))
    v h.nonzero h.indep hu (by positivity)
    (fun i ↦ mul_le_mul (h.bounded i) (hw' i) (zero_le_logHeight₁ _) (by positivity))
  obtain ⟨hz,hh,htrans⟩ := hr.transfer v h.indep hb hv h.root
  have hc : c ≠ 0 := by
    intro hc
    have hn := Short.nontorsion (monomial_not_root h.indep hb)
      (z := (1:K)) ⟨1,by decide,one_pow _⟩ hr.ne
    rw [one_mul,← hr.identity,hc] at hn
    simp at hn
  have hsize : 500000 * (d:ℝ)^3 * ∏ i, logHeight₁ (w i) ≤ R := by
    have hh := hr.height
    change _ ≤ ((2:ℝ)^2 * ((↑(q-1:ℕ):ℝ)*V)) at hh
    unfold R
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (d:ℝ)^3 by positivity),mul_le_mul_of_nonneg_right hle (show 0 ≤ (d:ℝ)^3*V by positivity)]
  have hc' (i) : |(c i:ℝ)| ≤ B * R := by
    refine (hr.coeff i).trans ?_
    change (↑(Nat.factorial 2):ℝ)*(B*(4096*d^2*V))*↑(q-1:ℕ)*(36*d) ≤ _
    norm_num [Nat.factorial,R]
    linarith only [mul_le_mul_of_nonneg_right hle (show 0 ≤ B*d^3*V by positivity),
      show 0 ≤ B*d^3*V*q by positivity]
  apply h.fail.not_ge
  exact htrans.trans ((LargePair.power hm rfl hp hp' hvp hnorm hρ he hB hR hr.nonzero hr.indep hclose
    hc hc' hsize hz hh).trans (LargePair.budget hd hq h.pos h.small hB hV rfl hρ he hR'))

theorem estimate_pair_large_char (v : FinitePlace K) (hs : s = 3)
    (hp : 2*Module.finrank ℚ K+1 < p) (hp' : p.Prime) (hvp : v (p:K) < 1)
    (hnorm : ∃ f : ℕ, 0 < f ∧ normQ v = p^f)
    (hu : ∀ i, u i ≠ 0) (hi : Independent u) (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1)
    (hB : 1 ≤ B) (hb : ∀ i, |(b i:ℝ)| ≤ B) (hy : 1-z*∏ i, u i ^ b i ≠ 0)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    -log (v (1-z*∏ i, u i ^ b i)) ≤
      U s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ := by
  by_contra! he
  exact (show Violation v s u b z B δ from
    ⟨by omega,hu,hi,hz,hB,hb,hy,hδ,hδ',he⟩).large_char hs hp hp' hvp hnorm
end

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
