import Conjectures.Goldbach.DswStepGammaProgression.Prices

/- Allow the test count to vary with the degree of each signal. -/
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
open GpFruit.Nuclear.Cube GammaProg.Pins GammaProg.Ranks
variable {p b n m s t d j z : ℕ} [Fact p.Prime] [NeZero b]
variable {i k u e l : ℕ}

def terms (t z d u : ℕ) :=
  (t+(z-1)).choose (z-1) * t.choose d * (t+u).choose (u+1)

def charge (t z d l i : ℕ) :=
  if i ≤ l then terms t z d (l-i) else 0

def bill (s z R F : ℕ) := (2*(s+3-z)*R + 2*z*F) / (s+5)

def owed (t s z d i : ℕ) :=
  bill s z (due t s d i) (charge t z d (s+1) i)

def cap (t s z d : ℕ) :=
  (6*(s+3-z)+2)*(t.choose d * Small.B t s) / (3*(s+5))

lemma short_terms (hu : u ≤ z-1) (t e : ℕ) :
    score (t+1) e u ≤ terms (t+1) z e u := by
  refine (score_le _ _ _).trans ((row_upper (by omega : 1 ≤ t+1) e u).trans ?_)
  have hm := Principal.split_multi (u+1) t t
  rw [Nat.multichoose_eq,Nat.multichoose_eq,show u+1+(t+t)-1=2*(t+1)-2+u by omega,
    show u+1+t-1=t+u by omega,← Nat.choose_symm (show t+t ≤ 2*(t+1)-2+u by omega),
    show 2*(t+1)-2+u-(t+t)=u by omega] at hm
  have h1 : (t+u).choose t ≤ (t+1+(z-1)).choose (z-1) := by
    rw [Nat.choose_symm_of_eq_add (show t+u=t+u from rfl)]
    have hf : (t+u).choose u ≤ (t+(z-1)).choose (z-1) := by
      rw [Nat.choose_symm_of_eq_add (show t+u=u+t by omega),
        Nat.choose_symm_of_eq_add (show t+(z-1)=z-1+t by omega)]
      exact Nat.choose_le_choose _ (by omega)
    exact hf.trans (Nat.choose_le_choose _ (by omega))
  have h2 : (t+u).choose t ≤ (t+1+u).choose (u+1) := by
    rw [Nat.choose_symm_of_eq_add (show t+1+u=u+1+t by omega)]
    exact Nat.choose_le_choose _ (by omega)
  unfold terms
  rw [mul_comm _ ((t+1).choose e),mul_assoc]
  exact Nat.mul_le_mul_left _ (hm.trans (Nat.mul_le_mul h1 h2))

lemma bill_add {R F : ℕ} (hh : 10*z+2 ≤ s+1) (M : ℕ) :
    bill s z R F + M ≤ bill s z (R+M) F := by
  rw [bill,bill,Nat.le_div_iff_mul_le (by omega),add_mul]
  have he := Nat.div_mul_le_self (2*(s+3-z)*R + 2*z*F) (s+5)
  linarith only [he,Nat.mul_le_mul_right M (show s+5 ≤ 2*(s+3-z) by omega)]

lemma bill_le {R F N : ℕ} (hz : 1 ≤ z) (hh : 10*z+2 ≤ s+1) (hu : u ≤ s+1)
    (ha : (u+4)*N ≤ 2*(u+2)*R)
    (hb : z-1 ≤ u+1 → (u+4)*N ≤ 2*(u+1-(z-1))*R + 2*(z-1+1)*F)
    (hc : u ≤ z-1 → R ≤ F) : N ≤ bill s z R F := by
  have hN : N ≤ 2*R := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < u+4 by omega)
    linarith only [ha,Nat.zero_le R]
  rw [bill,Nat.le_div_iff_mul_le (by omega)]
  by_cases h : z-1 ≤ u+1
  · have h1 := hb h
    rw [Nat.sub_add_cancel hz] at h1
    have h2 := Nat.mul_le_mul_left (s+1-u) hN
    rw [show s+3-z=(s+1-u)+(u+1-(z-1)) by omega]
    have he : N*(s+5) = (s+1-u)*N + (u+4)*N := by
      rw [← add_mul,show s+1-u+(u+4)=s+5 by omega,mul_comm]
    rw [he]
    linarith only [h1,h2]
  have h3 := Nat.mul_le_mul_left (2*z) (hc (by omega))
  have h4 := Nat.mul_le_mul_left (s+1-u) hN
  have he : N*(s+5) = (s+1-u)*N + (u+4)*N := by
    rw [← add_mul,show s+1-u+(u+4)=s+5 by omega,mul_comm]
  rw [he]
  have hf : (s+1-u)*R+(u+2)*R = (s+3-z)*R+z*R := by
    rw [← add_mul,← add_mul,show s+1-u+(u+2)=s+3-z+z by omega]
  linarith only [h3,h4,ha,hf]

lemma test_bound {α β : Fin (t+1) → Bar p} (hp : 2 ≤ p) (h : Regular b 1 α β)
    (hz : 1 ≤ z) (hh : 10*z+2 ≤ s+1) (hu : u ≤ s+1) (he : e ≤ t) :
    Sheet p (GpFruit.radius p u ^ b) (signal b (t+1+u) e 1 α β)
      (bill s z (row (t+1) e u) (terms (t+1) z e u)) := by
  have hp' : Sheet p (GpFruit.radius p u ^ b) (probe b (t+1+u) e 1 α β)
      (bill s z (score (t+1) e u) (terms (t+1) z e u)) := by
    by_cases ht : 1 ≤ t
    · obtain ⟨r,a,c,hr⟩ := finite_probe h hp ht he u
      apply hr.sheet
      apply bill_le hz hh hu (probe_rank_sharp hp h ht he hr) _ (fun hs => short_terms hs _ _)
      intro hs
      have hw := weighed hp h ht he hr hs
      simpa only [terms,Mesh.count,add_comm (z-1) (t+1),
        Nat.choose_symm_of_eq_add (show t+1+(z-1)=t+1+(z-1) by rfl),
        show t+u+1=t+1+u by omega,mul_assoc] using hw
    have ht0 : t = 0 := by omega
    have he0 : e = 0 := by omega
    subst t e
    apply ((Sheet.zero p _).mono (Nat.zero_le _)).congr
    intro j _
    simp [probe,crown]
  rcases he.eq_or_lt with he|he
  · subst e
    obtain ⟨v,hv,hev⟩ := probe_constant h u
    have h1 := constant_sheet p (GpFruit.radius p u ^ b)
      (T:=fun _ => v) ⟨v,hv,fun _ _ => rfl⟩
    rw [← score_credit]
    exact ((hp'.add h1).mono (bill_add hh _)).congr fun j hj => (hev j hj).symm
  rw [probe_lt he] at hp'
  simpa only [score,ite_eq_right (by omega : e+1 ≠ t+1),Nat.sub_zero] using hp'


lemma charge_sum (ht : 1 ≤ t) (hk : l ≤ k) (z d : ℕ) :
    (∑ i ∈ range (k+1), charge t z d l i) ≤
      (t+(z-1)).choose (z-1) * t.choose d * (t+l+1).choose (l+1) := by
  unfold charge
  rw [← sum_filter]
  have he : (range (k+1)).filter (fun i => i ≤ l) = range (l+1) := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    omega
  have hr := sum_range_reflect (terms t z d) (l+1)
  rw [Nat.add_sub_cancel] at hr
  rw [he,hr]
  simp only [terms,← mul_sum]
  apply Nat.mul_le_mul_left
  have hh := hockey (t-1) (l+1)
  rw [sum_range_succ',show t-1+(l+1)+1=t+l+1 by omega] at hh
  simp only [show ∀ i : ℕ, t-1+(i+1)=t+i from fun i => by omega] at hh
  exact le_of_eq_of_le rfl ((Nat.le_add_right _ _).trans_eq hh)

lemma charge_next (t z d l i : ℕ) :
    charge t z d (l+1) (i+1) = charge t z d l i := by
  simp only [charge,Nat.add_le_add_iff_right,Nat.add_sub_add_right]

lemma degree_next (ht : 1 ≤ t) (hd : d ≤ t) :
    t.choose (d-1) ≤ t*t.choose d := by
  cases d with
  | zero => simpa
  | succ d =>
    rw [Nat.add_sub_cancel]
    calc
      _ ≤ t.choose d*(t-d) := Nat.le_mul_of_pos_right _ (by omega)
      _ = t.choose (d+1)*(d+1) := (Nat.choose_succ_right_eq _ _).symm
      _ ≤ _ := by rw [mul_comm t]; gcongr

lemma terms_ratio (hl : 2 ≤ l) (t : ℕ) :
    3*((t+l+1).choose (l+1) + t*(t+l).choose l) ≤ 4*(t+1)*(t+l).choose l := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < l+1 by omega)
  rw [mul_assoc 3,add_mul,← Nat.add_one_mul_choose_eq]
  have hh : 3*((t+l+1)+t*(l+1)) ≤ 4*(t+1)*(l+1) := by nlinarith
  convert Nat.mul_le_mul_right ((t+l).choose l) hh using 1 <;> ring

lemma split_cost (hz : 1 ≤ z) (hl : 2 ≤ l) (t : ℕ) :
    3*z*((t+(z-1)).choose (z-1)*((t+l+1).choose (l+1)+t*(t+l).choose l)) ≤
      Prices.cost z l t := by
  have hh : (t+(z-1)).choose (z-1)*(t+1) ≤ (t+z).choose z*z := by
    have he := Nat.add_one_mul_choose_eq (t+(z-1)) (z-1)
    rw [show t+(z-1)+1=t+z by omega,Nat.sub_add_cancel hz] at he
    rw [← he,mul_comm (t+z)]
    exact Nat.mul_le_mul_left _ (by omega)
  have h1 := Nat.mul_le_mul_left (z*(t+(z-1)).choose (z-1)) (terms_ratio hl t)
  have h2 := Nat.mul_le_mul_right (4*z*(t+l).choose l) hh
  unfold Prices.cost
  linarith only [h1,h2]

lemma total_charge (ht : 1 ≤ t) (hd : d ≤ t) (hz : 1 ≤ z) (hs : 2 ≤ s)
    (hc : Prices.cost z (s+1) t ≤ Small.B t s) (hk : s+1 ≤ k) :
    3*z*((∑ i ∈ range (k+1), charge t z d (s+1) i) +
      ∑ i ∈ range (k+1), charge t z (d-1) (s+1) (i+1)) ≤
      t.choose d * Small.B t s := by
  simp_rw [charge_next]
  have h1 := charge_sum ht hk z d
  have h2 := charge_sum ht (by omega : s ≤ k) z (d-1)
  have h3 := h2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (degree_next ht hd)))
  refine (Nat.mul_le_mul_left _ (Nat.add_le_add h1 h3)).trans ?_
  rw [show t+(s+1)=t+s+1 by omega]
  have h4 := (split_cost hz (by omega : 2 ≤ s+1) t).trans hc
  rw [show t+(s+1)=t+s+1 by omega] at h4
  convert Nat.mul_le_mul_left (t.choose d) h4 using 1
  ring


lemma cap_of_sum {N F : ℕ}
    (hn : N*(s+5) ≤ 2*(s+3-z)*(t.choose d * Small.B t s) + 2*z*F)
    (hc : 3*z*F ≤ t.choose d * Small.B t s) : N ≤ cap t s z d := by
  rw [cap,Nat.le_div_iff_mul_le (by positivity)]
  linarith only [hn,hc]

lemma owed_mul (t s z d i : ℕ) :
    owed t s z d i * (s+5) ≤ 2*(s+3-z)*due t s d i + 2*z*charge t z d (s+1) i :=
  Nat.div_mul_le_self _ _

lemma owed_pair (t s z d i : ℕ) :
    (owed t s z d i + if d = 0 then 0 else owed t s z (d-1) (i+1))*(s+5) ≤
      2*(s+3-z)*(due t s d i + if d = 0 then 0 else due t s (d-1) (i+1)) +
      2*z*(charge t z d (s+1) i + charge t z (d-1) (s+1) (i+1)) := by
  have ha := owed_mul t s z d i
  have hb := owed_mul t s z (d-1) (i+1)
  split
  · simp only [add_zero,mul_add]
    linarith only [ha,Nat.zero_le (2*z*charge t z (d-1) (s+1) (i+1))]
  linarith only [ha,hb]

lemma owed_inside (ht : 1 ≤ t) (hd : d < t) (hz : 1 ≤ z) (hs : 2 ≤ s)
    (hc : Prices.cost z (s+1) t ≤ Small.B t s) (hk : k+d=t+1+s) :
    (∑ i ∈ range (k+1), (owed t s z d i + if d = 0 then 0 else owed t s z (d-1) (i+1))) ≤
      cap t s z d := by
  refine cap_of_sum ?_ (total_charge ht hd.le hz hs hc (by omega : s+1 ≤ k))
  rw [← due_count ht hd hk,sum_mul,← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => owed_pair _ _ _ _ _

lemma owed_edge (ht : 1 ≤ t) (hz : 1 ≤ z) (hs : 2 ≤ s)
    (hh : 10*z+2 ≤ s+1) (hc : Prices.cost z (s+1) t ≤ Small.B t s) :
    Nat.multichoose t (s+1) + (∑ i ∈ range (s+2), owed t s z (t-1) (i+1)) ≤
      cap t s z t := by
  refine cap_of_sum ?_ (total_charge ht (le_refl t) hz hs hc (le_refl (s+1)))
  rw [← top_count ht,add_mul,mul_add (2*_),add_assoc]
  have ha := Nat.mul_le_mul_left (Nat.multichoose t (s+1)) (show s+5 ≤ 2*(s+3-z) by omega)
  rw [mul_comm _ (2*_)] at ha
  apply Nat.add_le_add ha
  rw [sum_mul,mul_add (2*z),add_left_comm]
  refine le_add_of_nonneg_of_le (Nat.zero_le _) ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => owed_mul _ _ _ _ _

lemma signal_one_sheet (hp : 2 ≤ p) (hz : 1 ≤ z) (hh : 10*z+2 ≤ s+1)
    {α β : Fin t → Bar p} (ha : Regular b 1 α β)
    (he : e < t) (hn : e ≤ n) (hi : i+n=t+1+s) :
    Sheet p (GpFruit.radius p s ^ b)
      (fun j => (((p^b:ℕ):ℤ)^i)^j * signal b n e 1 α β j) (owed t s z e i) := by
  by_cases hl : i ≤ s+1
  · rw [owed,due,charge,ite_eq_left hl,ite_eq_left hl]
    cases t with
    | zero => omega
    | succ t =>
      have h0 := test_bound hp ha hz hh (by omega : s+1-i ≤ s+1) (by omega : e ≤ t)
      rw [show t+1+(s+1-i) = n by omega,GpFruit.radius] at h0
      exact shift_scale h0 (by omega)
  have h0 := outside ha hn (by omega : n ≤ t)
  apply (shift_scale (i:=i) (k:=0) _ (by omega)).mono (Nat.zero_le _)
  simpa only [pow_zero,inv_one,one_pow] using h0

variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

lemma charged_slice (hp : 2 ≤ p) (hz : 1 ≤ z) (hh : 10*z+2 ≤ s+1)
    (ha : Regular b 1 x y) (hd : d < t)
    (hk : k+d=t+1+s) (hi : i ≤ k) :
    Sheet p (GpFruit.radius p s ^ b) (fun j =>
      (((p^b:ℕ):ℤ)^i)^j * signal b (k-i+d) d 1 (tail x) (advanced x y i) j +
      if d = 0 then 0 else
        (((p^b:ℕ):ℤ)^(i+1))^j * signal b (k-i+(d-1)) (d-1) 1 (tail x)
          (advanced x y (i+1)) j)
      (owed t s z d i + if d = 0 then 0 else owed t s z (d-1) (i+1)) := by
  have h0 := signal_one_sheet (i:=i) (n:=k-i+d) hp hz hh (advance_regular ha i) hd
    (by omega) (by omega)
  by_cases hd0 : d = 0
  · simpa only [ite_eq_left hd0,add_zero] using h0
  simp only [ite_eq_right hd0]
  exact h0.add (signal_one_sheet hp hz hh (advance_regular ha (i+1))
    (by omega) (by omega) (by omega))

theorem charged_packet (hp : 2 ≤ p) (ht : 1 ≤ t) (hd : d ≤ t) (hs : 2 ≤ s)
    (hz : 1 ≤ z) (hh : 10*z+2 ≤ s+1) (hc : Prices.cost z (s+1) t ≤ Small.B t s)
    (ha : Regular b 1 x y) (hk : k+d=t+1+s) :
    Sheet p (GpFruit.radius p s ^ b) (packet b k d x y) (cap t s z d) := by
  rcases hd.eq_or_lt with hd|hd
  · subst d
    rw [show k = s+1 by omega]
    let R := GpFruit.radius p s ^ b
    let f (i j : ℕ) := (((p^b:ℕ):ℤ)^(i+1))^j *
        signal b (s+1-i+(t-1)) (t-1) 1 (tail x) (advanced x y (i+1)) j
    have hf (i : ℕ) (hi : i ∈ range (s+2)) : Sheet p R (f i) (owed t s z (t-1) (i+1)) := by
      have hil := mem_range.mp hi
      exact signal_one_sheet hp hz hh (advance_regular ha (i+1)) (by omega)
        (Nat.le_add_left _ _) (by omega)
    have hb := constant_sheet p R (bottom_fixed ha (s+1))
    apply ((hb.add (Sheet.sum _ hf)).mono (owed_edge ht hz hs hh hc)).congr
    intro j _
    simp only [packet,bottomLine,ite_eq_right (by omega : t ≠ 0),sum_add_distrib,f]
  exact (Sheet.sum (range (k+1)) (fun i hi => charged_slice hp hz hh ha hd hk
    (Nat.le_of_lt_succ (mem_range.mp hi)))).mono (owed_inside ht hd hz hs hc hk)


/- Estimate the negative part on each absolute value band. -/
theorem negative_general_charged (hp : 2 ≤ p) (h : Regular b τ x y)
    {r u : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (ht : 1 ≤ t) (hd : d ≤ t)
    (htwo : 2 ≤ s) (hz0 : 1 ≤ z) (hwide : 10*z+2 ≤ s+1)
    (hcost : Prices.cost z (s+1) t ≤ Small.B t s)
    (hd₀ : PowerData (probe b (t+1+s) d τ x y) r a c)
    (ι : ℂ_[p] ≃+* ℂ) (hu : u ⊆ r) (hr : Thin ι (p^b:ℕ) u) :
    (∑ z ∈ u,c z) ≤ cap t s z d := by
  let e := Fintype.equivFin (Positions (t+1+s) d)
  let _ : LinearOrder (Positions (t+1+s) d) := LinearOrder.lift' e e.injective
  let _ : LinearOrder (Option (Fin t)) :=
    LinearOrder.lift' (finSuccEquiv t).symm (finSuccEquiv t).symm.injective
  let _ : NeZero (orderOf τ) := ⟨(orderOf_pos τ).ne'⟩

  have ha := h.power (orderOf τ)
  rw [pow_orderOf_eq_one] at ha
  apply negative_probe hp (by simpa) h (pow_orderOf_eq_one τ) hd (by omega) hd₀ _ ι hu hr
  rw [Nat.add_sub_cancel_left]
  exact charged_packet hp ht hd htwo hz0 hwide hcost ha (by omega)

def reduced_charged (q : ℝ) (t d s z : ℕ) :=
  let first := 2*(s+2)*row (t+1) d s / (s+4)
  let second := cap t s z d
  (first:ℝ) * Real.sqrt q^s + (second:ℝ) * (q/(q-1) * Real.sqrt q^(s+1))

def adjusted_charged (q : ℝ) (t d s z : ℕ) :=
  let first := 2*(s+2)*score (t+1) d s / (s+4)
  let second := cap t s z d
  (first:ℝ) * Real.sqrt q^s + (second:ℝ) * (q/(q-1) * Real.sqrt q^(s+1))

theorem adjusted_bound_charged (hp : 2 ≤ p) (h : Regular b τ x y) (ht : 1 ≤ t) (hd : d ≤ t) (s : ℕ)
    (htwo : 2 ≤ s) (hz0 : 1 ≤ z) (hwide : 10*z+2 ≤ s+1)
    (hcost : Prices.cost z (s+1) t ≤ Small.B t s)
    (hq : 10 ≤ ((p^b:ℕ):ℝ)) :
    |(probe b (t+1+s) d τ x y 1 : ℝ)| ≤ adjusted_charged (p^b:ℕ) t d s z := by
  obtain ⟨r,a,c,hr⟩ := finite_probe h hp ht hd s
  obtain ⟨ι⟩ := PhasePath.cp_equiv p
  have hg := growth_probe h ht hd s
  have hs : 0 < Real.sqrt (p^b:ℕ) := Real.sqrt_pos_of_pos (by linarith)
  have hl : (∑ z ∈ r,a z) ≤ 2*(s+2)*score (t+1) d s / (s+4) := by
    rw [Nat.le_div_iff_mul_le (by omega),mul_comm]
    exact probe_rank_sharp hp h ht hd hr
  have hc : Band ((p^b:ℕ):ℝ) (fun z => ‖ι z‖) r c
      (cap t s z d) := by
    intro u hu R hR
    exact negative_general_charged hp h ht hd htwo hz0 hwide hcost hr ι hu ⟨R,hR⟩
  have hi (z : ℂ_[p]) (hz : z ∈ r) : 0 < ‖ι z‖ := norm_pos_iff.mpr
    ((map_ne_zero_iff ι ι.injective).mpr (by rintro rfl;exact hr.1 hz))
  refine (hr.at_one ι).trans (add_le_add ?_ (hc.tight hq hi (pow_pos hs _).le ?_))
  · refine (mass r a _ (pow_pos hs s).le ?_).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hl) (by positivity))
    exact fun z hz ha => positive_height hp h ht hd hr ι z hz (Nat.pos_of_ne_zero ha)
  exact fun z hz ha => hr.poles ι hs hg hz (.inr ha)


lemma general_mass_charged (hp : 2 ≤ p) (h : Regular b τ x y) (ht : 1 ≤ t) (hd : d ≤ t) (s : ℕ)
    (htwo : 2 ≤ s) (hz0 : 1 ≤ z) (hwide : 10*z+2 ≤ s+1)
    (hcost : Prices.cost z (s+1) t ≤ Small.B t s)
    (hq : 10 ≤ ((p^b:ℕ):ℝ)) :
    |(measured b (t+1+s) d τ x y : ℝ)| ≤ reduced_charged (p^b:ℕ) t d s z := by
  have hh := adjusted_bound_charged hp h ht hd s htwo hz0 hwide hcost hq
  rw [← signal_one]
  rcases hd.eq_or_lt with hd|hd
  · subst d
    have hx := abs_sub_le (signal b (t+1+s) t τ x y 1:ℝ) (probe b (t+1+s) t τ x y 1:ℝ) 0
    simp only [sub_zero] at hx
    refine hx.trans ?_
    refine le_trans (add_le_add (probe_distance h s) hh) ?_
    have hq₀ : 1 ≤ Real.sqrt (p^b:ℕ) := Real.one_le_sqrt.mpr (by linarith)
    have h1 := credit (W:=2*(s+2)) (w:=s+4) (by omega) (by omega)
      (score (t+1) t s) ((t+s).choose s)
    rw [score_credit] at h1
    unfold adjusted_charged reduced_charged
    dsimp only
    rw [← add_assoc,add_comm (((t+s).choose s):ℝ)]
    apply add_le_add_left
    refine le_trans (add_le_add (le_refl _)
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (n:=s) hq₀))) ?_
    rw [← add_mul,← Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) (by positivity)
  rw [probe_lt hd] at hh
  simpa only [adjusted_charged,score,ite_eq_right (by omega : d+1 ≠ t+1),Nat.sub_zero,reduced_charged] using hh

open Polynomial

theorem prog_uniform_charged {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K p]
    {g a : K[X]} (hp : 2 ≤ p) (hq : 10 ≤ Fintype.card K) (ht : 1 ≤ t) (hd : d ≤ t)
    (hsq : Squarefree g) (he : g.natDegree = t+1) (ha : IsCoprime a g) (s : ℕ)
    (htwo : 2 ≤ s) (hz0 : 1 ≤ z) (hwide : 10*z+2 ≤ s+1)
    (hcost : Prices.cost z (s+1) t ≤ Small.B t s) :
    |prog (t+1+s) d g a| ≤ reduced_charged (Fintype.card K) t d s z := by
  obtain ⟨l,_,hl⟩ := FiniteField.card K p
  let _ : NeZero (l:ℕ) := ⟨l.pos.ne'⟩
  let _ : Algebra (ZMod p) K := ZMod.algebra _ _
  let f := (IsAlgClosed.lift (R:=ZMod p) : K →ₐ[ZMod p] Bar p).toRingHom
  obtain ⟨π,α,β,hi,hu,hv,hn,hw⟩ := actual_words f hl
    (show d ≤ t+1+s by omega) hsq he ha
  rw [hw,hl]
  rw [hl] at hq
  exact general_mass_charged hp ⟨hi,hu,hv,hn⟩ ht hd s htwo hz0 hwide hcost (by exact_mod_cast hq)
end GammaProg.Labels
end

noncomputable section
open Finset Polynomial GammaBezoutAux
open scoped Classical
namespace GammaProg.Small
open Ranks Labels
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {t s d z : ℕ} {q : ℝ}

lemma charged_balance {A N : ℝ} (hq : 10 ≤ q) (hs : 8 ≤ s)
    (hz : z ≤ s+3) (hw : 2*((s:ℝ)+5) ≤ q*(2*z+3))
    (ha : 0 ≤ A) (h : N * (3*(s+5)) ≤ (6*((s+3-z:ℕ):ℝ)+2) * A) :
    N * (q/(q-1) * Real.sqrt q ^ (s+1)) + 25/18 * A ≤ 2 * A * Real.sqrt q ^ (s+1) := by
  have ht : 0 < q-1 := by linarith
  rw [Nat.cast_sub hz,Nat.cast_add,Nat.cast_ofNat] at h
  have h1 : N * (3*((s:ℝ)+5)) * q ≤ (6*(s+5)-1) * A * (q-1) := by
    linarith only [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ q),
      mul_le_mul_of_nonneg_right hw ha, ha]
  have h2 : 25/18 * (3*((s:ℝ)+5)) ≤ Real.sqrt q^(s+1) := by
    have hs' : (8:ℝ) ≤ s := by exact_mod_cast hs
    have hh : 0 ≤ ((s:ℝ)+5)*(s-8) := mul_nonneg (by positivity) (by linarith)
    linarith only [mean_room hq (by omega : 2 ≤ s), hh]
  have h3 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (Real.sqrt_nonneg q) (s+1))
  have h4 := mul_le_mul_of_nonneg_right h2 (mul_nonneg ha ht.le)
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < 3*((s:ℝ)+5) by positivity)
  linarith only [h3,h4]

lemma reducing_charged (hq : 10 ≤ q) (hs : 8 ≤ s) (hz : z ≤ s+3)
    (hw : 2*((s:ℝ)+5) ≤ q*(2*z+3)) (ht : 1 ≤ t) :
    reduced_charged q t d s z + 25/18 * ((t.choose d:ℝ) * B t s) ≤
      budget q (t+1+s) (t+1) d := by
  let M := 2*(s+2)*row (t+1) d s / (s+4)
  let N := cap t s z d
  have hm : M ≤ 2 * ((t+1).choose d * A t s) := by
    have ha := row_upper (m:=t+1) (by omega) d s
    rw [show 2*(t+1)-2 = 2*t by omega] at ha
    change row (t+1) d s ≤ (t+1).choose d * A t s at ha
    apply Nat.le_of_mul_le_mul_right _ (show 0 < s+4 by omega)
    have hl : M*(s+4) ≤ 2*(s+2)*row (t+1) d s := Nat.div_mul_le_self _ _
    linarith only [hl,Nat.mul_le_mul_left (2*(s+2)) ha,Nat.zero_le ((t+1).choose d * A t s)]
  have hn : N * (3*(s+5)) ≤ (6*(s+3-z)+2) * (t.choose d * B t s) :=
    Nat.div_mul_le_self _ _
  have he := charged_balance (s:=s) (A:=(t.choose d:ℝ) * B t s) (N:=N) hq hs hz hw
    (by positivity) (by exact_mod_cast hn)
  have hf := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hm)
    (pow_nonneg (Real.sqrt_nonneg q) s)
  push_cast at hf
  rw [budget_split (by linarith) ht]
  change M * Real.sqrt q^s + N * (q/(q-1)*Real.sqrt q^(s+1)) + _ ≤ _
  linarith only [he,hf]

theorem remaining : Remaining K := by
  intro t s d g a hm hw hg he hsq ha
  by_cases hv : t ≤ (Fintype.card K)^2*(s+2)/10
  · obtain ⟨z,hz,hh,hg0,hc⟩ := Prices.price hm hw hv
    let p := ringChar K
    have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
    have hq : 10 ≤ Fintype.card K := by exact_mod_cast hm.big
    have hp := prog_uniform_charged (Fact.out : p.Prime).two_le hq hm.pos hm.deg hsq he ha s
      hm.two hz hh hc
    have hm' := Principal.mean_bound hg he hm.pos hm.deg (by omega) s
    refine (abs_sub _ _).trans ((add_le_add hp hm').trans ?_)
    exact reducing_charged hm.big (by omega) (by omega) (by exact_mod_cast hg0) hm.pos
  exact Prices.large hm (lt_of_not_ge hv) hg he ha

end GammaProg.Small
end

