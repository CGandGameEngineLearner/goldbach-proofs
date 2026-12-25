import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LargeResidueEstimate

-- RamNodes

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Ramified
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r d c : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ} {M : ℕ}
open LargePair

def nodes : ℕ → ℕ
  | 0 => 400
  | 1 => 2200
  | 2 => 12000
  | 3 => 60000
  | 4 => 350000
  | _ => 5650000

def mult : ℕ → ℕ
  | 0 => 900
  | 1 => 575
  | 2 => 482
  | 3 => 435
  | 4 => 390
  | _ => 275

def width (d c i : ℕ) := nodes i * (d*c) * factor c i

lemma two (h : Sizes d c) : (2:ℝ) ≤ c := by
  have hh := h.two
  have hl := h.lo
  exact_mod_cast (show 2 ≤ c by
    by_contra! he
    interval_cases c <;> norm_num at hl <;> omega)

theorem schedule (h : Sizes d c) (hp : 0 < P) (hl : ∀ i, 1 ≤ L i)
    (hf : ∀ i, L i ≤ 720*(d*c)*P) (hv : ∏ i, L i = 518400*d^2*c*P) :
    LinearSchedule L (2500*P) (fun _ ↦ 1880000*d*c^3) (fun _ ↦ 91*P)
      (width d c 5) (mult 5*P+1) := by
  have hd := h.two
  have hc := h.pos
  refine ⟨fun _ _ ↦ le_rfl,fun _ _ ↦ le_rfl,?_,?_,?_⟩
  · norm_num [width,factor,nodes]
    linarith only [show 0 < d*c^3 by positivity]
  · simp [mult];omega
  intro ν hν S hS
  have hg (i : Option (Fin 2)) : 1 ≤ extDeg L (2500*P) i := by
    cases i with
    | none => exact Nat.succ_le_of_lt (by change 0 < 2500*P;positivity)
    | some j => exact hl j
  have hprod := (prod_le_prod_of_subset_of_one_le (subset_univ S) (fun i _ _ ↦ hg i))
  rw [Fintype.prod_option, show (∏ i, extDeg L (2500*P) (some i)) = 518400*d^2*c*P from hv] at hprod
  have hbig : 6 * (2500*P*(518400*d^2*c*P)) < 1880000*d*c^3 * (91*P+2).choose 2 := by
    linarith only [Nat.mul_le_mul_left (d*c^3) (Five.choose_lower (91*P)),
      Nat.mul_le_mul_left (d*c*P^2) h.lo,show 0 < d*c^3*P^2 by positivity]
  rw [Fintype.card_fin] at hν ⊢
  interval_cases ν
  · obtain ⟨i,rfl⟩ := card_eq_one.mp hS
    have ht : extDeg L (2500*P) i ≤ 2500*(d*c)*P := by
      cases i with
      | none =>
        change 2500*P ≤ _
        exact Nat.mul_le_mul_right P (Nat.le_mul_of_pos_right _ (by positivity))
      | some j => exact (hf j).trans (by gcongr;norm_num)
    norm_num [Nat.factorial]
    linarith only [ht,Nat.mul_le_mul_left (d*P) (Nat.le_self_pow (by decide : 3 ≠ 0) c),
      show 0 < d*c^3 by positivity]
  · norm_num [Nat.factorial]
    change _ ≤ 2500*P*(518400*d^2*c*P) at hprod
    rw [add_assoc, show (1:ℕ)+1 = 2 by rfl]
    omega
  · norm_num [Nat.factorial]
    change _ ≤ 2500*P*(518400*d^2*c*P) at hprod
    omega
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Ramified

-- RamCost

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Ramified
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r d c : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ} {M : ℕ}
open LargePair

lemma support (h : Sizes d c) (hp : 0 < P) :
    log (518400*d^2*c*P*(2500*P+1):ℕ) ≤ 50*(c:ℝ)*P := by
  have hc := two h
  have hd := h.two
  have hc0 := h.pos
  have hp' : (1:ℝ) ≤ P := by exact_mod_cast hp
  have hh : (d:ℝ) ≤ c^2 := by exact_mod_cast h.lo
  have h1 := Five.log_num 1296518400 22 (by norm_num) (by decide)
  have h2 : (↑(518400*d^2*c*P*(2500*P+1):ℕ):ℝ) ≤
      (↑(1296518400:ℕ):ℝ)*(P:ℝ)^2 * c^5 := by
    push_cast
    calc
      _ ≤ 518400*((c:ℝ)^2)^2*c*P*(2501*P) := by gcongr;linarith
      _ = _ := by ring
  apply (log_le_log (by positivity) h2).trans
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast at *
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < P by positivity),
    log_le_sub_one_of_pos (show (0:ℝ) < c by positivity),
    mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg c (α := ℝ)),
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg P (α := ℝ))]

lemma arch_le (h : Sizes d c) (hp : 0 < P) {N l a : ℕ}
    (ha : a ≤ c^2) (hl : 4 ≤ l) (hn : (↑(N+1:ℕ):ℝ) ≤ 2.71^l) :
    arch 1 (2500*P) (N*(d*c)*a) ≤ (2 + 2500 * (1+(l:ℝ))) * c*P := by
  have hc := two h
  have hc' : (1:ℝ) ≤ c := by linarith
  have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
  have h1 : log (1 + (N:ℝ)) ≤ l := by
    simpa [add_comm] using Five.log_num (N+1) l hn (by omega)
  have h2 : log (1 + (N:ℝ)*(d*c)*a) ≤ (l:ℝ) + 5*((c:ℝ)-1) := by
    have ha' : (a:ℝ) ≤ c^2 := by exact_mod_cast ha
    have hh : 1 + (N:ℝ)*(d*c)*a ≤ (1+N)*c^5 := by
      rw [add_mul,one_mul]
      refine add_le_add (one_le_pow₀ hc') ?_
      have hd' : (d:ℝ) ≤ c^2 := by exact_mod_cast h.lo
      calc
        _ ≤ (N:ℝ)*(c^2*c)*c^2 := by gcongr
        _ = _ := by ring
    refine (log_le_log (by positivity) hh).trans ?_
    rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat]
    exact add_le_add h1 (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) (by norm_num))
  have hl' : (4:ℝ) ≤ l := by exact_mod_cast hl
  have h3 : 1 + log (1 + (N:ℝ)*(d*c)*a) ≤ (1+(l:ℝ))*c := by nlinarith
  unfold arch
  push_cast
  rw [div_one]
  linarith only [one_le_mul_of_one_le_of_one_le hc' hP,
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg P (α := ℝ))]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Ramified

-- RamRate

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Ramified
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r d c : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ} {M : ℕ}
open LargePair

def size (m N l : ℕ) : ℝ :=
  70 + 90001 * 0.694 + 2500 * (1+(l:ℝ)) + m*40 + N*7

lemma rate_le (h : Sizes d c) (hp : 0 < P) (hd : Module.finrank ℚ K = d)
    (hρ : 1 ≤ ρ) (hz : (Z:ℝ) ≤ 90001*ρ*P*c)
    (hb : (c:ℝ)*M*boxCost u L 0 ≤ 7*ρ*P) {N l a b : ℕ}
    (ha : a ≤ c^2) (hb' : 1 ≤ b) (hab : a ≤ b*c)
    (hl : 4 ≤ l) (hn : (↑(N+1:ℕ):ℝ) ≤ 2.71^l) (m : ℕ) :
    rate M u L (518400*d^2*c*P) 1 (2500*P) Z (m*P) (N*(d*c)*a) (37*ρ*c) ≤
      size m N l * (ρ*P*d*c*b) := by
  have hc := two h
  have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
  have h1 := arch_le h hp ha hl hn
  have h2 := support h hp
  have h3 : 2 ≤ (c:ℝ)*ρ := by nlinarith
  have h4 : (b:ℝ) ≥ 1 := by exact_mod_cast hb'
  have h5 : 0 ≤ boxCost u L 0 := boxCost_nonneg _ _ _
  have hbox : (M:ℝ)*(N*(d*c)*a)*boxCost u L 0 ≤ N*7*(ρ*P*d*c*b) := by
    have hle := mul_le_mul_of_nonneg_right (show (a:ℝ) ≤ b*(c:ℝ) by exact_mod_cast hab)
      (show 0 ≤ (M:ℝ)*boxCost u L 0 by positivity)
    linarith only [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (N:ℝ)*d*c),
      mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (N:ℝ)*d*c*b)]
  let x := (log (518400*d^2*c*P*(2500*P+1):ℕ) + 1 +
    (Z*log 2 + (1 + arch 1 (2500*P) (N*(d*c)*a) + (↑(m*P:ℕ):ℝ)*(6*↑(1:ℕ))) +
      (↑(m*P:ℕ):ℝ)*(37*ρ*c)))
  let y : ℝ := 70 + 90001 * 0.694 + 2500 * (1+(l:ℝ)) + m*40
  have hx : x ≤ y*(ρ*P*c) := by
    have hh := le_mul_of_one_le_left (show 0 ≤ (P:ℝ)*c by positivity) hρ
    unfold x y
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h2 ⊢
    linarith only [h1,h2,hh,hz,
      mul_le_mul_of_nonneg_right h3 (show 0 ≤ (m:ℝ)*P by positivity),
      one_le_mul_of_one_le_of_one_le (show 1 ≤ (c:ℝ) by linarith) hP,
      mul_le_mul_of_nonneg_left (show log 2 ≤ 0.694 by linarith [log_two_lt_d9]) (Nat.cast_nonneg Z (α := ℝ)),
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg l (α := ℝ))]
  have hy : 0 ≤ y := by unfold y;positivity
  rw [rate,hd]
  change (d:ℝ)*x + (↑(M*(N*(d*c)*a):ℕ):ℝ)*boxCost u L 0 ≤ (y+N*7)*(ρ*P*d*c*b)
  rw [add_mul]
  simp only [Nat.cast_mul]
  refine add_le_add ?_ hbox
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  rw [← mul_assoc y _ (b:ℝ)]
  exact le_trans (le_of_eq (by ring)) (le_mul_of_one_le_right (by positivity) h4)
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Ramified

-- RamCount

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Ramified
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r d c : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ} {M : ℕ}
open LargePair

lemma count (h : Sizes d c) (hp : 0 < P) (hd : Module.finrank ℚ K = d)
    (hρ : 1 ≤ ρ) (hz : (Z:ℝ) ≤ 90001*ρ*P*c) (hz' : 90000*ρ*P*c ≤ (Z:ℝ))
    (hb : (c:ℝ)*M*boxCost u L 0 ≤ 7*ρ*P) :
    let A := rate M u L (518400*d^2*c*P) 1 (2500*P) Z (900*P) (width d c 0) (37*ρ*c)
    2 * (log 5 + 2*A) * (width d c 0 * (900*P + 2).choose 2:ℕ) <
      (Z:ℝ) * log 2 * (518400*d^2*c*P*(2500*P):ℕ) := by
  intro A
  have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
  have hd0 := h.two
  have hc := h.pos
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
  have h1 : log 5 + 2*A ≤ 247000 * (ρ*P*d*c) := by
    have hx := rate_le h hp hd hρ hz hb (N := 400) (l := 7) (a := 1) (b := 1)
      (Nat.one_le_pow _ _ hc) le_rfl (by omega) (by decide) (by norm_num) 900
    change A ≤ _ at hx
    norm_num [size] at hx
    linarith only [hx,Five.log5.2,one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hρ hP) hd') hc']
  have h2 : (↑(width d c 0 * (900*P+2).choose 2:ℕ):ℝ) ≤ 200*(902*(P:ℝ))^2*d*c := by
    have h' := Nat.cast_le (α := ℝ) |>.mpr (Five.choose_upper P hp)
    simp [width,nodes,factor] at h' ⊢
    linarith only [mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (d:ℝ)*c)]
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2))
    h2 (by positivity) (by positivity)) ?_
  have h3 := mul_le_mul hz' (show 0.693 ≤ log 2 by linarith [log_two_gt_d9])
    (by norm_num) (Nat.cast_nonneg Z)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (P:ℝ)^2*d^2*c),
    show 0 < ρ*(P:ℝ)^3*d^2*c^2 by positivity]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Ramified

-- RamStep

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Ramified
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r d c : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ} {M : ℕ}
open LargePair

def logCeil : ℕ → ℕ
  | 0 => 8
  | 1 => 10
  | 2 => 12
  | 3 => 13
  | _ => 16

lemma limits (i : ℕ) (hi : i < 5) :
    let S := size (mult (i+1)) (nodes (i+1)) (logCeil i)
    (↑(nodes (i+1)+1:ℕ):ℝ) ≤ 2.71^(logCeil i) ∧
    S + 2500 + 2500 < nodes i * ((mult i:ℝ) - mult (i+1)) ∧
    S + 2500 + (1 + 2 * nodes i * ((mult i:ℝ)+1)) * 0.667 ≤ 225000000 := by
  interval_cases i <;> norm_num [size,mult,nodes,logCeil]

lemma step (h : Sizes d c) (hp : 0 < P) (hd : Module.finrank ℚ K = d)
    (hρ : 1 ≤ ρ) (hz : (Z:ℝ) ≤ 90001*ρ*P*c)
    (hb : (c:ℝ)*(↑(p^r:ℕ):ℝ)*boxCost u L 0 ≤ 7*ρ*P)
    (hl : loss v p ≤ 0.667*ρ*d) (i : ℕ) (hi : i < 5) :
    let A := rate (p^r) u L (518400*d^2*c*P) 1 (2500*P) Z (mult (i+1)*P)
      (width d c (i+1)) (37*ρ*c) + (↑(2500*P:ℕ):ℝ) * loss v p
    A + (↑(2500*P:ℕ):ℝ) * ρ <
      (width d c i * (mult i*P+1-mult (i+1)*P):ℕ) * ρ ∧
    A + errorCost v p (width d c i) (mult i*P+1) ≤ 225000000 * (ρ*P*d^2*c^2) := by
  intro A
  obtain ⟨h0,h1,h2⟩ := limits i hi
  obtain ⟨hf,hc,hab,_,_⟩ := factor_bounds h hi
  have ha : factor c (i+1) ≤ c^2 := by
    have := h.pos
    have hx := Nat.one_le_pow 2 c this
    have hy := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) c
    unfold factor
    split_ifs <;> omega
  have hr := rate_le h hp hd hρ hz hb ha hf hab
    (show 4 ≤ logCeil i by interval_cases i <;> decide) h0 (mult (i+1))
  let T := ρ*P*d*c*factor c i
  have hd0 := h.two
  have hc0 := h.pos
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc0
  have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
  have hF : (1:ℝ) ≤ factor c i := by exact_mod_cast hf
  have ht : 0 < T := by unfold T;positivity
  have ht' : ρ*P*d ≤ T :=
    (le_mul_of_one_le_right (by positivity) hc1).trans (le_mul_of_one_le_right (by positivity) hF)
  have hs : ρ*P ≤ T := (le_mul_of_one_le_right (by positivity) hd1).trans ht'
  have ha' : A ≤ (size (mult (i+1)) (nodes (i+1)) (logCeil i) + 2500)*T := by
    unfold A width
    rw [Nat.cast_mul,Nat.cast_ofNat]
    unfold T at ht' ⊢
    linarith only [hr,ht',mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg P (α := ℝ)),
      show 0 ≤ ρ*P*d by positivity]
  constructor
  · have hh : (↑(mult i*P:ℕ):ℝ) ≤ (↑(mult i*P+1-mult (i+1)*P):ℕ) +
        (↑(mult (i+1)*P:ℕ):ℝ) := by
      exact_mod_cast (show mult i*P ≤ mult i*P+1-mult (i+1)*P+mult (i+1)*P by omega)
    unfold width
    simp only [Nat.cast_mul,Nat.cast_ofNat] at hh ⊢
    unfold T at *
    linarith only [ha',mul_lt_mul_of_pos_right h1 ht,hs,
      mul_le_mul_of_nonneg_left hh (show 0 ≤ (nodes i:ℝ)*ρ*d*c*factor c i by positivity)]
  · have he : errorCost v p (width d c i) (mult i*P+1) ≤
        (1+2*(nodes i:ℝ)*(mult i+1:ℝ))*0.667*(T*d) := by
      unfold errorCost width
      refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
      push_cast
      have hsmall : ρ ≤ T := (le_mul_of_one_le_right (by positivity) hP).trans hs
      have hsmall' := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg d (α := ℝ))
      unfold T at hsmall' ⊢
      linarith only [hsmall',mul_le_mul_of_nonneg_left hP
        (show 0 ≤ (nodes i:ℝ)*ρ*d^2*c*factor c i by positivity)]
    have ht'' : T*d ≤ ρ*P*d^2*c^2 := by
      unfold T
      linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc : (factor c i:ℝ) ≤ c)
        (show 0 ≤ ρ*P*d^2*c by positivity)]
    have hn : 0 ≤ size (mult (i+1)) (nodes (i+1)) (logCeil i) + 2500 := by unfold size;positivity
    have ha'' := ha'.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ht.le hd1) hn)
    linarith only [ha'',he,mul_le_mul_of_nonneg_right h2 (show 0 ≤ T*d by positivity),ht'']
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Ramified

-- RamPlan

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Ramified
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r d c : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ} {M : ℕ}
open LargePair

lemma field_data (h : LocalForm (s := 3) v u t B p r) (hd : Module.finrank ℚ K = d)
    (hd' : 2 ≤ d) (hp : p ≤ 2*d+1) (he : ρ = 1.5 * log (normQ v)) :
    gain v = ρ ∧ 1 ≤ ρ ∧ loss v p ≤ 0.667*ρ*d := by
  have hf : (normQ v).minFac = p := by
    obtain ⟨f,hf,he⟩ := h.norm
    rw [he,h.prime.pow_minFac hf.ne']
  have hq : (2:ℝ) ≤ normQ v := by exact_mod_cast normQ_gt v
  have hq' := logQ_pos v
  refine ⟨by rw [gain,hd,hf,if_neg (by omega),if_pos (by omega),he],?_,?_⟩
  · linarith [log_two_gt_d9,log_le_log (by norm_num) hq]
  have hn := nat_local v h.prime.ne_zero
  rw [hd] at hn
  have hx : 0 < (p:ℝ) := by exact_mod_cast h.prime.pos
  have hl := log_le_log hx (Nat.cast_le (α := ℝ) |>.mpr h.config.le)
  have h1 : (1:ℝ) ≤ ↑(p-1:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt h.prime.one_lt
  rw [he,loss,div_le_iff₀ (by linarith)]
  linarith only [hn,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg d (α := ℝ)),
    mul_le_mul_of_nonneg_right h1 (show 0 ≤ log (normQ v)*d by positivity),
    show 0 ≤ log (normQ v)*d by positivity]

theorem lower (h : LocalForm (s := 3) v u t B p r) (hs : Sizes d c)
    (hd : Module.finrank ℚ K = d) (hp' : p ≤ 2*d+1) (hv : ∀ i, v (1-u i) < 1)
    (he : ρ = 1.5 * log (normQ v))
    (hp : 0 < P) (hl : ∀ i, 1 ≤ L i) (hf : ∀ i, L i ≤ 720*(d*c)*P)
    (hvol : ∏ i, L i = 518400*d^2*c*P)
    (hb : (c:ℝ)*(↑(p^r:ℕ):ℝ)*boxCost u L 0 ≤ 7*ρ*P)
    (hw : ∃ i, L i < (t i).natAbs) :
    exp (-((1 + log (2*B*(720*(d:ℝ)*c*P)) / (37*ρ*c))*(225000000*(ρ*P*d^2*c^2)))) ≤
      ‖form v p r u t‖ := by
  have hd0 := hs.two
  have hc0 := hs.pos
  obtain ⟨hg,hρ,hlo⟩ := field_data h hd hd0 hp' he
  let Z := ⌈90000*ρ*P*c⌉₊
  have hz' : 90000*ρ*P*c ≤ (Z:ℝ) := Nat.le_ceil _
  have hz : (Z:ℝ) ≤ 90001*ρ*P*c := by
    have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
    have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc0
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 90000*ρ*P*c by positivity),
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hρ hP) hc1]
  have hc : Capacity v u L (518400*d^2*c*P) := Or.inr ⟨hv,hvol ▸
    prod_le_prod (s := univ) (fun i _ ↦ Nat.le_succ (L i))⟩
  have hfull : (2:ℕ).factorial * ∏ i, L i ≤ 1880000*d*c^3 * (91*P+1).choose 1 := by
    rw [hvol,Nat.choose_one_right]
    norm_num [Nat.factorial]
    linarith only [Nat.mul_le_mul_left (d*c*P) hs.lo,show 0 < d*c^3*P by positivity,
      show 0 < d*c^3 by positivity]
  let Q : LinearPlan (s := 3) v u (225000000*(ρ*P*d^2*c^2)) p r :=
    ⟨L,518400*d^2*c*P,by positivity,hc,720*d*c*P,by exact_mod_cast
      (show 1 ≤ 720*d*c*P from Nat.succ_le_of_lt (by positivity)),
      fun i ↦ by exact_mod_cast (show L i ≤ 720*d*c*P by rw [mul_assoc 720];exact hf i),
      2500*P,1,le_rfl,37*ρ*c,by positivity,Z,900*P,5,
      width d c,fun i ↦ mult i*P+1,rfl,count hs hp hd hρ hz hz' hb,
      fun i hi ↦ by
        rw [Nat.add_sub_cancel,hg]
        exact step hs hp hd hρ hz hb hlo i hi,fun _ ↦ 1880000*d*c^3,fun _ ↦ 91*P,
      schedule hs hp hl hf hvol,hfull⟩
  refine h.linear_pair rfl Q (by positivity) ?_
  obtain ⟨i,hi⟩ := hw
  refine ⟨i,hi.trans_le (Nat.le_mul_of_pos_left _ (show 0 < 1880000*d*c^3 by positivity)),?_⟩
  change 2 * (2500*P*L i) < 1880000*d*c^3 * (91*P+1) * (t i).natAbs
  rw [← mul_assoc]
  refine (Nat.mul_lt_mul_of_pos_left hi (by positivity : 0 < 2*(2500*P))).trans_le
    (Nat.mul_le_mul_right _ ?_)
  linarith only [Nat.le_mul_of_pos_left P (show 0 < d*c^3 by positivity),show 0 < d*c^3 by positivity]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Ramified

-- RamBox

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Ramified
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r d c : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ} {M : ℕ}
open LargePair

lemma weight (h : LocalForm (s := 3) v u t B p r) (hs : Sizes d c)
    (hd : Module.finrank ℚ K = d) (hv : ∀ i, v (1-u i) < 1)
    (hρ : 1 ≤ ρ) (he : ρ = 1.5 * log (normQ v)) (i : Fin 2) {x : ℝ} (hx : 2 ≤ x) :
    let H := logHeight₁ (u i)
    let a := ⌈824*d^2*x*H/ρ⌉₊
    0 < a ∧ 824*d^2*x*H ≤ ρ*a ∧ ρ*a ≤ 852*d^2*x*H := by
  intro H a
  have hn : 1-u i ≠ 0 := sub_ne_zero.mpr (by simpa using
    (h.indep.not_root i 1 (by decide)).symm)
  have hh := (discrete v hn (hv i)).trans ((liouville v hn).trans (logHeight₁_sub_le _ _))
  rw [totalWeight_eq_finrank,hd,logHeight₁_one] at hh
  have hd0 := hs.two
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hv' := height_floor _ (h.nonzero i) (h.indep.not_root i)
  rw [hd,div_le_iff₀ (by positivity)] at hv'
  have hH : 0 < H := Short.ht_pos h.nonzero h.indep i
  have h1 : (d:ℝ) ≤ 36*d^2*H := by
    unfold H
    linarith only [mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg d)]
  have h2 : H ≤ (d:ℝ)^2*H := le_mul_of_one_le_left hH.le (one_le_pow₀ hd1)
  have h3 : ρ ≤ 28*d^2*x*H := by
    change _ ≤ _ * _ + 0 + H at hh
    linarith only [hh,he,h1,h2,mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9])
      (Nat.cast_nonneg d (α := ℝ)),mul_le_mul_of_nonneg_left hx (show 0 ≤ (d:ℝ)^2*H by positivity),
      show 0 ≤ (d:ℝ)^2*H by positivity]
  have h0 : 0 < ρ := by linarith
  have hp : 0 < 824*d^2*x*H/ρ := by positivity
  refine ⟨Nat.ceil_pos.mpr hp,?_,?_⟩
  · rw [mul_comm ρ]; exact (div_le_iff₀ h0).mp (Nat.le_ceil _)
  · have h4 := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one hp.le) h0
    rw [mul_add,mul_div_cancel₀ _ h0.ne'] at h4
    unfold a
    linarith only [h4,h3]

lemma wide (h : LocalForm (s := 3) v u t B p r) (hs : Sizes d c)
    (hd : Module.finrank ℚ K = d) (hp : 0 < P) (hρ : 1 ≤ ρ)
    (hb : (c:ℝ)*(↑(p^r:ℕ):ℝ)*boxCost u L 0 ≤ 7*ρ*P)
    (hP : ρ^2*P ≤ 750000 * d^4 * (c:ℝ)^3 * ∏ i, logHeight₁ (u i)) :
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
  have hc1 : (1:ℝ) ≤ (c:ℝ)*↑(p^r:ℕ) := by
    exact_mod_cast Nat.mul_pos hs.pos (pow_pos h.prime.pos r)
  have h2 : (1:ℝ) ≤ P := by exact_mod_cast hp
  let V := ∏ i, logHeight₁ (u i)
  have h3 : ((d:ℝ)^4*c^3) ≤ (d:ℝ)^8 := by
    have hc : (c:ℝ) ≤ d := by exact_mod_cast hs.le
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 3) (by positivity : 0 ≤ (d:ℝ)^4)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hd1 (by decide)
  have h4 : scale 3 d V = 25769803776 * (d:ℝ)^8 * V := by
    norm_num [scale,window,N,UnitFiniteProductEstimate.P]
    field_simp
    <;> ring
  rw [h4] at h1
  change ρ^2*P ≤ 750000 * d^4 * (c:ℝ)^3 * V at hP
  have h5 : 0 ≤ V := prod_nonneg (fun i _ ↦ zero_le_logHeight₁ _)
  linarith only [hP,h1,hu,hb,le_mul_of_one_le_left (boxCost_nonneg u L 0) hc1,
    mul_le_mul_of_nonneg_right h3 h5,one_le_mul_of_one_le_of_one_le hρ h2,
    mul_le_mul_of_nonneg_right (le_self_pow₀ hρ (by decide : (2:ℕ) ≠ 0)) (Nat.cast_nonneg P)]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Ramified

-- RamLower

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Ramified
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r d c : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ} {M : ℕ}
open LargePair

theorem local_lower (h : LocalForm (s := 3) v u t B p r) (hs : Sizes d c)
    (hd : Module.finrank ℚ K = d) (hp' : p ≤ 2*d+1) (hv : ∀ i, v (1-u i) < 1)
    (he : ρ = 1.5 * log (normQ v)) :
    ∃ P : ℕ, 0 < P ∧ ρ^2*P ≤ 750000*d^4*(c:ℝ)^3 * ∏ i, logHeight₁ (u i) ∧
      exp (-((1 + log (2*B*(720*(d:ℝ)*c*P)) / (37*ρ*c))*(225000000*(ρ*P*d^2*c^2)))) ≤
        ‖form v p r u t‖ := by
  have hρ := (field_data h hd hs.two hp' he).2.1
  let a := ⌈824*d^2*c*logHeight₁ (u 0)/ρ⌉₊
  let b := ⌈824*d^2*c^2*logHeight₁ (u 1)/ρ⌉₊
  let L : Fin 2 → ℕ := ![720*d*b,720*(d*c)*a]
  let P := a * b
  have hc := two hs
  obtain ⟨ha,ha1,ha2⟩ := weight h hs hd hv hρ he 0 hc
  obtain ⟨hb,hb1,hb2⟩ := weight h hs hd hv hρ he 1 (show 2 ≤ (c:ℝ)^2 by nlinarith)
  have hp : 0 < P := Nat.mul_pos ha hb
  have hd0 := hs.two
  have hc0 := hs.pos
  have hP : ρ^2*P ≤ 750000*d^4*(c:ℝ)^3 * ∏ i, logHeight₁ (u i) := by
    unfold P a b
    rw [Nat.cast_mul,Fin.prod_univ_two]
    have h0 := zero_le_logHeight₁ (u 0)
    have h1 := zero_le_logHeight₁ (u 1)
    have hx := mul_le_mul ha2 hb2 (by positivity) (by positivity)
    linarith only [hx,show 0 ≤ (d:ℝ)^4*c^3*logHeight₁ (u 0)*logHeight₁ (u 1) by positivity]
  have hl (i) : 1 ≤ L i := by
    apply Nat.succ_le_of_lt
    fin_cases i
    · exact Nat.mul_pos (by positivity : 0 < 720*d) hb
    · exact Nat.mul_pos (by positivity : 0 < 720*(d*c)) ha
  have hf (i) : L i ≤ 720*(d*c)*P := by
    fin_cases i
    · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right d hc0))
        (Nat.le_mul_of_pos_left b ha)
    · exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right a hb)
  have hvol : ∏ i, L i = 518400*d^2*c*P := by
    simp [Fin.prod_univ_two,L,P]
    ring
  have hx : (c:ℝ)*(↑(p^r:ℕ):ℝ)*boxCost u L 0 ≤ 7*ρ*P := by
    have hpr : (↑(p^r:ℕ):ℝ) ≤ 4*d := by exact_mod_cast (hd ▸ h.depth_le : p^r ≤ 4*d)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpr (by positivity : 0 ≤ (c:ℝ)))
      (boxCost_nonneg u L 0)).trans ?_
    simp [boxCost,Fin.sum_univ_two,L,P,a,b]
    have h1 := mul_le_mul_of_nonneg_left ha1 (Nat.cast_nonneg b (α := ℝ))
    have h2 := mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg a (α := ℝ))
    unfold a at h2
    unfold b at h1
    linarith only [h1,h2,show 0 ≤ ρ*↑(⌈824*d^2*c*logHeight₁ (u 0)/ρ⌉₊:ℕ)*
      ↑(⌈824*d^2*c^2*logHeight₁ (u 1)/ρ⌉₊:ℕ) by positivity]
  exact ⟨P,hp,hP,lower h hs hd hp' hv he hp hl hf hvol hx (wide h hs hd hp hρ hx hP)⟩
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Ramified

-- RamConstants

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Ramified
open Real
noncomputable section
variable {q d c : ℕ} {B V R δ ρ : ℝ}

lemma A_bound (hd : 2 ≤ d) : 170000000000000*(d:ℝ)^8 ≤ A 3 d := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 1.38 ≤ log (2*(d:ℝ)) := by
    have hh := log_le_log (by norm_num : (0:ℝ) < 2*2) (show (2:ℝ)*2 ≤ 2*d by linarith)
    rw [log_mul (by norm_num) (by norm_num)] at hh
    linarith [log_two_gt_d9]
  have h3 : 2.3 ≤ log (6*(d:ℝ)) := by
    have hh := log_le_log (by norm_num : (0:ℝ) < 2^3*(3/2))
      (show (2:ℝ)^3*(3/2) ≤ 6*d by linarith)
    rw [log_mul (by norm_num) (by norm_num),log_pow,Nat.cast_ofNat] at hh
    linarith [log_two_gt_d9,one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 3/2)]
  have hx : 43 ≤ 16 * exp 1 := by linarith [exp_one_gt_d9]
  have hs : 1.6 ≤ sqrt 3 := by rw [le_sqrt (by norm_num) (by norm_num)];norm_num
  norm_num [A]
  calc
    _ ≤ (43*(d:ℝ))^8 * 3 * 1.6 * 2.3 * 1.38 := by
      linarith only [show 0 ≤ (d:ℝ)^8 by positivity]
    _ ≤ _ := by
      have := log_pos (by linarith : (1:ℝ) < 6*d)
      gcongr

lemma main_log (hd : 2 ≤ d) (hq : 1 < q) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hV : 0 < V)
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

lemma cp (hd : 2 ≤ d) (hq : 1 < q) (hV : 0 < V) (hR : R = 2000000*q*d^3*V)
    (hρ : 1 ≤ ρ) (he : ρ = 1.5 * log q) :
    125000000 * ((d:ℝ)^6*(R/ρ)) ≤ C 3 d q * P 3 d V := by
  norm_num [P,C]
  have hρq : log q = ρ / 1.5 := by rw [he];ring
  rw [hρq,hR]
  field_simp
  linarith only [A_bound hd,show 0 ≤ (d:ℝ)^8 by positivity]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Ramified

-- RamBudget

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Ramified
open Real
noncomputable section
variable {q d c : ℕ} {B V R δ ρ : ℝ}

def target (d : ℕ) (B R ρ : ℝ) :=
  110000*(d:ℝ)^6*R + (1+(10+log B+2*log R+4*log d)/74)*(1400000000*(d^6*(R/ρ)))

theorem budget (hd : 2 ≤ d) (hq : 1 < q) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hB : 1 ≤ B) (hV : 0 < V) (hR : R = 2000000*q*d^3*V)
    (hρ : 1 ≤ ρ) (he : ρ = 1.5 * log q) (hR' : 1 ≤ R/ρ) :
    target d B R ρ + d * log (B*R) ≤ U 3 d q V B δ := by
  have hp : 0 < P 3 d V := by unfold P;positivity
  have hd' : 0 < d := by omega
  have hq' := hq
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
  have h3 : T * log q = 2/3*d^6*R := by
    have hh : log q = 2/3*ρ := by rw [he];ring
    unfold T
    rw [hh]
    field_simp
  rw [log_mul (by positivity) (by positivity)]
  unfold target
  unfold T at *
  linarith only [h1,h2,h3,ht',show 0 ≤ (d:ℝ)^6*R by positivity,
    mul_le_mul_of_nonneg_right ht hl,mul_le_mul_of_nonneg_right ht hl',
    mul_nonneg ht' hl,mul_nonneg ht' hl',mul_nonneg ht' hd₀]

open LargePair
lemma plan_cost {L : ℝ} {P : ℕ} (hs : Sizes d c) (hP : 0 < P)
    (hρ : 1 ≤ ρ) (hR : ρ^2*P ≤ 1.5*d*(c:ℝ)^3*R) (hL : 1 ≤ L) (hb : L ≤ B*R)
    (hB : 1 ≤ B) (hr : 1 ≤ R) :
    (1 + log (2*L*(720*(d:ℝ)*c*P))/(37*ρ*c))*(225000000*(ρ*P*d^2*c^2)) ≤
      target d B R ρ := by
  have hd := hs.two
  have hc := hs.pos
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hc2 : (c:ℝ)^2 ≤ 2*d := by exact_mod_cast hs.hi
  have hc4 : (c:ℝ)^4 ≤ 4*d^2 := by
    linarith only [pow_le_pow_left₀ (sq_nonneg _) hc2 2]
  have hc5 : (c:ℝ)^5 ≤ 4*d^3 := by
    linarith only [mul_le_mul hc4 (show (c:ℝ) ≤ d by exact_mod_cast hs.le)
      (Nat.cast_nonneg _) (by positivity)]
  have h2 : 225000000*(ρ*P*d^2*c^2) ≤ 1400000000*((d:ℝ)^6*(R/ρ)) := by
    rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hR (show 0 ≤ (d:ℝ)^2*c^2 by positivity),
      mul_le_mul_of_nonneg_right hc5 (show 0 ≤ (d:ℝ)^3*R by positivity),
      show 0 ≤ (d:ℝ)^6*R by positivity]
  have h3 : 720*(d:ℝ)*c*P ≤ 4320*d^4*R := by
    have hl := one_le_pow₀ (n := 2) hρ
    linarith only [mul_le_mul_of_nonneg_right hR (show 0 ≤ (d:ℝ)*c by positivity),
      mul_le_mul_of_nonneg_right hc4 (show 0 ≤ (d:ℝ)^2*R by positivity),
      mul_le_mul_of_nonneg_right hl (by positivity : (0:ℝ) ≤ (P:ℝ)*d*c)]
  have hh : log (2*L*(720*(d:ℝ)*c*P)) ≤ 10 + log B + 2*log R+4*log d := by
    have h4 : 2*L*(720*(d:ℝ)*c*P) ≤ 8640*B*R^2*d^4 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)) h3
        (by positivity) (by positivity)).trans_eq (by ring)
    refine (log_le_log (by positivity) h4).trans ?_
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_pow,log_pow]
    have hv := Five.log_num 8640 10 (by norm_num) (by decide)
    push_cast at hv ⊢
    linarith
  have hl := log_nonneg hB
  have hl' := log_nonneg hr
  have hdl := log_natCast_nonneg d
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  refine mul_le_mul (add_le_add le_rfl (div_le_div₀ (by positivity) hh (by norm_num) ?_))
    h2 (by positivity) (by positivity)
  nlinarith [two hs]
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Ramified

-- RamPower

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Ramified
open NumberField Height Real Finset Feldman
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r d c : ℕ}
    {u : Fin 2 → K} {t : Fin 2 → ℤ} {B : ℝ} {P : ℕ} {L : Fin 2 → ℕ}
    {ρ : ℝ} {Z : ℕ} {M : ℕ}
open LargePair

theorem power {R : ℝ} {z : K} {b : Fin 2 → ℤ}
    (hs : Sizes d c) (hd : Module.finrank ℚ K = d)
    (hp : p ≤ 2*d+1) (hp' : p.Prime) (hvp : v (p:K) < 1)
    (hnorm : ∃ f : ℕ, 0 < f ∧ normQ v = p^f)
    (hρ : 1 ≤ ρ) (he : ρ = 1.5 * log (normQ v))
    (hB : 1 ≤ B) (hr : ρ ≤ R) (hu : ∀ i, u i ≠ 0) (hi : Independent u)
    (hv : ∀ i, v (1-u i) < 1) (h0 : b ≠ 0) (hb : ∀ i, |(b i:ℝ)| ≤ B*R)
    (hV : 500000 * (d:ℝ)^3 * ∏ i, logHeight₁ (u i) ≤ R)
    (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1) (hy : 1-z*∏ i, u i ^ b i ≠ 0) :
    -log (v (1-z*∏ i, u i ^ b i)) ≤ target d B R ρ + d*log (B*R) := by
  obtain ⟨g,t,hg,hgB,ht,htB,hb'⟩ := primitive_factor hb h0
  rw [prod_factor _ hb',zpow_natCast] at hy ⊢
  let x := ∏ i, u i ^ t i
  let V := ∏ i, logHeight₁ (u i)
  have hn := monomial_not_root hi ht.ne
  have ha : v (1-x) < 1 := principal_prod v _ (fun i ↦ PrincipalPair.principal_int (hv i) (t i)) univ
  have hunit := unit_of_close v ha
  have hd0 := hs.two
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hR := hρ.trans hr
  have hV' : 0 ≤ V := prod_nonneg (fun i _ ↦ zero_le_logHeight₁ _)
  change 500000 * (d:ℝ)^3 * V ≤ R at hV
  have htar : 110000*(d:ℝ)^6*R ≤ target d B R ρ := by
    have := log_nonneg hB
    have := log_nonneg hR
    have := log_nonneg hd1
    unfold target
    exact le_add_of_nonneg_right (by positivity)
  have hq : Module.finrank ℚ K * log (normQ v) ≤ target d B R ρ + d*log (B*R) := by
    rw [hd]
    refine le_trans ?_ (le_add_of_le_of_nonneg htar (mul_nonneg (Nat.cast_nonneg _)
      (log_nonneg (one_le_mul_of_one_le_of_one_le hB hR))))
    have h1 : log (normQ v) ≤ R := by linarith [logQ_pos v]
    have h2 : (d:ℝ) ≤ 110000*(d:ℝ)^6 := by
      linarith [le_self_pow₀ hd1 (by decide : (6:ℕ) ≠ 0)]
    exact mul_le_mul h2 h1 (logQ_pos v).le (by positivity)
  by_cases hnear : v (1-z*x^g) < 1
  swap
  · exact (neg_nonpos.mpr (log_nonneg (not_lt.mp hnear))).trans
      ((mul_nonneg (Nat.cast_nonneg _) (logQ_pos v).le).trans hq)
  have hpq : p ≤ normQ v := by
    obtain ⟨f,hf,hq⟩ := hnorm
    rw [hq]
    exact Nat.le_self_pow hf.ne' _
  by_cases hlow : 1 + logHeight₁ x ≤ scale 3 (Module.finrank ℚ K) V
  · rcases lt_or_ge (v (1-z*x^g)^(p-1)) (v (p:K)) with hl|hl
    swap
    · have hle : v (p:K) ≤ v (1-z*x^g) := hl.trans
        ((pow_le_pow_of_le_one (apply_nonneg _ _) hnear.le
          (show 1 ≤ p-1 by have := hp'.two_le;omega)).trans_eq (pow_one _))
      have hpos := FinitePlace.pos_iff (w := v) |>.mpr (Nat.cast_ne_zero.mpr hp'.ne_zero)
      exact (neg_le_neg (log_le_log hpos hle)).trans ((nat_local v hp'.ne_zero).trans
        ((mul_le_mul_of_nonneg_left (log_le_log (by exact_mod_cast hp'.pos) (Nat.cast_le.mpr hpq))
          (Nat.cast_nonneg _)).trans hq))
    obtain ⟨k,hk,hzk⟩ := hz
    obtain ⟨m,hm,hmd,hmx,hml⟩ := small_deep_power v hp' hpq ha hn
    have hmx' : 1-x^m ≠ 0 := sub_ne_zero.mpr (hn m hm).symm
    have hx := FinitePlace.pos_iff (w := v) |>.mpr hmx'
    have hgp : 0 < v (g:K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hg.ne')
    have hh := log_le_log (mul_pos hx hgp) (cancel_torsion v hp' hvp hk hzk hnear hl hmx hml)
    rw [log_mul hx.ne' hgp.ne'] at hh
    have hL := (liouville v hmx').trans (logHeight₁_sub_le _ _)
    rw [totalWeight_eq_finrank, logHeight₁_one, add_zero, logHeight₁_pow,hd] at hL
    have hg' := nat_local v hg.ne'
    rw [hd] at hlow hmd hg'
    have h4 : scale 3 d V = 25769803776 * (d:ℝ)^8 * V := by
      norm_num [scale,window,N,UnitFiniteProductEstimate.P]
      field_simp
      <;> ring
    rw [h4] at hlow
    have h6 : (d:ℝ) ≤ (d:ℝ)^6 * R := (le_self_pow₀ hd1 (by decide : (6:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) hR)
    change -log (v (1-z*x^g)) ≤ _
    linarith only [hh,hL,h6,hg',htar,
      mul_le_mul_of_nonneg_left (log_le_log (by positivity) hgB) (Nat.cast_nonneg d (α := ℝ)),
      mul_le_mul_of_nonneg_left hV (show 0 ≤ (d:ℝ)^6 by positivity),
      mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg d (α := ℝ)),
      mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ 2*d by exact_mod_cast hmd) (zero_le_logHeight₁ x),
      mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9]) (Nat.cast_nonneg d (α := ℝ)),
      show 0 ≤ (d:ℝ)^6*R by positivity, Nat.cast_nonneg d (α := ℝ)]
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i ↦ |(t i:ℝ)|) univ_nonempty
  let L := |(t j:ℝ)|
  have hm (i) : |(t i:ℝ)| ≤ L := hj i (mem_univ i)
  have hl : window 3 (Module.finrank ℚ K) < L := lt_of_not_ge
    (fun hh ↦ hlow (scale_small hu hi fun i ↦ (hm i).trans hh))
  obtain ⟨r,hr2,hr'⟩ := choose_depth (show 0 < 2 * Module.finrank ℚ K by omega) hp'
  have H : LocalForm (s := 3) v u t L p r :=
    ⟨by decide,hu,hi,ht,hm,⟨j,rfl⟩,hl,lt_of_not_ge hlow,hunit,
      fun _ i ↦ unit_of_close v (hv i),hp',hvp,hnorm,by omega,hr2,by omega⟩
  obtain ⟨P,hP,hP',hlo⟩ := local_lower H hs hd hp hv he
  have hR' : ρ^2*P ≤ 1.5*d*(c:ℝ)^3*R := by
    change ρ^2*P ≤ 750000 * d^4 * (c:ℝ)^3 * V at hP'
    linarith only [hP',mul_le_mul_of_nonneg_left hV (show 0 ≤ (d:ℝ)*c^3 by positivity)]
  have h' := plan_cost hs hP hρ hR' ((window_ge 3 Module.finrank_pos).trans hl.le) (htB j) hB hR
  rcases reduce_to_power v hn hz hg hgB hnear hp' hvp hpq H.depth with h1|h1
  · exact h1.trans hq
  rw [hd] at h1
  refine h1.trans (add_le_add ?_ le_rfl)
  have hl' := (le_log_iff_exp_le (norm_pos_iff.mpr H.form_ne)).mpr hlo
  rw [H.form_eq] at hl'
  exact (neg_le.mp hl').trans h'
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Ramified

-- RamResidue

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {s : ℕ}
    {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K} {δ B : ℝ}
variable {p : ℕ}

theorem Violation.small_char (h : Violation v s u b z B δ)
    (hs : s = 3) (hp : p ≤ 2*Module.finrank ℚ K+1) (hp' : p.Prime) (hvp : v (p:K) < 1)
    (hnorm : ∃ f : ℕ, 0 < f ∧ normQ v = p^f) : False := by
  subst s
  let d := Module.finrank ℚ K
  have hd : 2 ≤ d := by
    have hd0 : 0 < d := Module.finrank_pos
    by_contra! he
    exact h.degree_one rfl (show d = 1 by omega)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  obtain ⟨m,hm⟩ := LargePair.sizes hd
  have hq := normQ_gt v
  let q := normQ v
  let V := ∏ i, logHeight₁ (u i)
  let R := 2000000*(q:ℝ)*d^3*V
  let ρ := 1.5 * log q
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hρ : 1 ≤ ρ := by
    unfold ρ
    linarith [log_two_gt_d9,log_le_log (by norm_num) hq']
  have he : ρ = 1.5*log q := rfl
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
  have hR : ρ ≤ R := by linarith [(le_div_iff₀ hρ0).mp hR']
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
  exact htrans.trans ((Ramified.power hm rfl hp hp' hvp hnorm hρ he hB hR hr.nonzero hr.indep hclose
    hc hc' hsize hz hh).trans (Ramified.budget hd hq h.pos h.small hB hV rfl hρ he hR'))

theorem Violation.pair (h : Violation v s u b z B δ) (hs : s = 3) : False := by
  obtain ⟨p,hp,hvp,f,hf,hq⟩ := residue_prime v
  rcases lt_or_ge (2*Module.finrank ℚ K+1) p with h1|h1
  · exact h.large_char hs h1 hp hvp ⟨f,hf,hq⟩
  · exact h.small_char hs h1 hp hvp ⟨f,hf,hq⟩
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- PairComplete

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Short
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {s : ℕ}
    {u : Fin (s-1) → K} {b : Fin (s-1) → ℤ} {z : K} {δ B : ℝ}


theorem estimate_pair (v : FinitePlace K) (hs : s = 3)
    (hu : ∀ i, u i ≠ 0) (hi : Independent u) (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1)
    (hB : 1 ≤ B) (hb : ∀ i, |(b i:ℝ)| ≤ B) (hy : 1-z*∏ i, u i ^ b i ≠ 0)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    -log (v (1-z*∏ i, u i ^ b i)) ≤
      U s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ := by
  by_contra! he
  exact (show Violation v s u b z B δ from
    ⟨by omega,hu,hi,hz,hB,hb,hy,hδ,hδ',he⟩).pair hs

theorem estimate_triple_with_nonunit {u : Fin 3 → K} {b : Fin 3 → ℤ}
    (v : FinitePlace K) (hn : ¬ ∀ i, v (u i) = 1)
    (hu : ∀ i, u i ≠ 0) (hi : Independent u) (hz : ∃ k : ℕ, 0 < k ∧ z^k = 1)
    (hB : 1 ≤ B) (hb : ∀ i, |(b i:ℝ)| ≤ B) (hy : 1-z*∏ i, u i ^ b i ≠ 0)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    -log (v (1-z*∏ i, u i ^ b i)) ≤
      U 4 (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ := by
  by_contra! he
  have h : Violation v 4 u b z B δ := ⟨by decide,hu,hi,hz,hB,hb,hy,hδ,hδ',he⟩
  obtain ⟨_,_,_,_,_,hh,_⟩ := h.nonunit (three_permits Module.finrank_pos) hn
  exact hh.pair rfl

lemma Violation.four (h : Violation v s u b z B δ) : 4 ≤ s := by
  have hs := h.data.1
  by_contra! he
  exact h.pair (by omega)
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
