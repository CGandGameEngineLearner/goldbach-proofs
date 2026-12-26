import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Sharp

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Boost
section
section
noncomputable section
open Finset GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime] {T : ℕ → ℤ} {U V : Block p}

variable {I : Type} {w : I → ℝ} {c : I → ℕ} {q : ℝ} {L : ℕ}

theorem Band.tight (hq : 10 ≤ q) {s : Finset I} (h : Band q w s c L)
    (hp : ∀ i ∈ s, 0 < w i) {R : ℝ} (hr : 0 ≤ R)
    (hw : ∀ i ∈ s, c i ≠ 0 → w i ≤ R) :
    ∑ i ∈ s, c i * w i ≤ L * (q/(q-1) * R) := by
  induction s using Finset.strongInductionOn generalizing R with
  | _ s ih =>
    by_cases hh : ∀ i ∈ s, c i = 0
    · rw [sum_eq_zero fun i hi => by simp [hh i hi]]
      have h1 : 0 < q-1 := by linarith
      positivity
    push Not at hh
    let u := s.filter fun i => c i ≠ 0
    have hu : u.Nonempty := ⟨hh.choose,mem_filter.mpr hh.choose_spec⟩
    obtain ⟨m,hm,hmax⟩ := u.exists_max_image w hu
    have hm' := mem_filter.mp hm
    have hm0 := hp m hm'.1
    have hq' : 0 < q := by linarith
    let a := s.filter fun i => w i ≤ w m ∧ w m < q * w i
    have ha : a ⊆ s := filter_subset _ _
    have hl := h a ha (w m) (fun i hi => (mem_filter.mp hi).2)
    have hma : m ∈ a := mem_filter.mpr ⟨hm'.1,le_rfl,
      lt_mul_of_one_lt_left hm0 (by linarith)⟩
    have hb : s \ a ⊂ s := ⟨sdiff_subset,fun he => (mem_sdiff.mp (he hm'.1)).2 hma⟩
    have hf (i) (hi : i ∈ s \ a) (hc : c i ≠ 0) : w i ≤ w m / q := by
      obtain ⟨his,hia⟩ := mem_sdiff.mp hi
      rw [le_div_iff₀ hq',mul_comm]
      exact le_of_not_gt fun h' => hia (mem_filter.mpr
        ⟨his,hmax i (mem_filter.mpr ⟨his,hc⟩),h'⟩)
    have htail := ih _ hb (fun t ht => h _ (ht.trans hb.1)) (fun i hi => hp i (hb.1 hi))
      (div_nonneg hm0.le hq'.le) hf
    have htop := (mass a c w hm0.le (fun i hi _ => (mem_filter.mp hi).2.1)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hm0.le)
    have hmR := hw _ hm'.1 hm'.2
    have hs : w m / q ≤ R / q := div_le_div_of_nonneg_right hmR hq'.le
    rw [← sum_sdiff ha]
    refine (add_le_add htail htop).trans ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h1 : 0 < q-1 := by linarith
    refine (add_le_add (mul_le_mul_of_nonneg_left hs (by positivity)) hmR).trans_eq ?_
    field_simp
    ring
end GammaProg.Freq
end
end
/- Use the sharper weights in the product formula before descending in the number of columns. -/
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime]
variable {s : Finset ℂ_[p]} {a b : ℂ_[p] → ℕ} {T U : ℕ → ℤ} {z : ℂ_[p]}
variable {R S : ℝ} {n m : ℕ}
variable {l t : ℕ} [NeZero l]
theorem PowerData.mass_bound_sharp (h : PowerData T s a b)
    (hg : ∀ ι : ℂ_[p] ≃+* ℂ, ∀ x ∈ s, 0 < a x → ‖ι x‖ ≤ Real.sqrt (p^l:ℕ)^t) :
    (t+4)*(∑ x ∈ s,a x) ≤ 2*(t+2)*(∑ x ∈ light (GpFruit.radius p t^l) s,a x) := by
  obtain ⟨ι⟩ := PhasePath.cp_equiv p
  have hq : 1 < ((p^l:ℕ):ℝ) := Nat.one_lt_cast.mpr
    (one_lt_pow₀ (Fact.out : p.Prime).one_lt (NeZero.ne l))
  have hs : 0 < Real.sqrt (p^l:ℕ) := Real.sqrt_pos_of_pos (zero_lt_one.trans hq)
  have hr := (pow_pos (GpFruit.radius_pos p t) l).le
  have hm := h.compare ι hr (pow_nonneg hs.le t) fun _ hx ha =>
    hg ι _ hx (Nat.pos_of_ne_zero ha)
  have he := compare_powers hq hr (radius_twenty p l t) hm
  linarith
end GammaProg.Freq
end

noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GpFruit.Nuclear.Cube GammaProg.Pins
open GammaProg.Ranks
variable {i k u e : ℕ}

lemma positive_height (hp : 2 ≤ p) (h : Regular b τ x y) (ht : 1 ≤ t) (hd : d ≤ t)
    {r : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (hr : PowerData (probe b (t+1+s) d τ x y) r a c) :
    ∀ ι : ℂ_[p] ≃+* ℂ, ∀ z ∈ r, 0 < a z → ‖ι z‖ ≤ Real.sqrt (p^b:ℕ)^s := by
  let e := Fintype.equivFin (Positions (t+1+s) d)
  let _ : LinearOrder (Positions (t+1+s) d) := LinearOrder.lift' e e.injective
  let _ : LinearOrder (Option (Fin t)) :=
    LinearOrder.lift' (finSuccEquiv t).symm (finSuccEquiv t).symm.injective
  intro ι z hz ha
  simpa only [Nat.add_sub_cancel_left] using positive_all_ext hp ht h hd
    (Nat.le_add_right (t+1) s) hr hz ha ι

theorem probe_rank_sharp (hp : 2 ≤ p) (h : Regular b τ x y) (ht : 1 ≤ t) (hd : d ≤ t)
    {r : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (hr : PowerData (probe b (t+1+s) d τ x y) r a c) :
    (s+4) * (∑ z ∈ r,a z) ≤ 2*(s+2)*score (t+1) d s := by
  let e := Fintype.equivFin (Positions (t+1+s) d)
  let _ : LinearOrder (Positions (t+1+s) d) := LinearOrder.lift' e e.injective
  let _ : LinearOrder (Option (Fin t)) :=
    LinearOrder.lift' (finSuccEquiv t).symm (finSuccEquiv t).symm.injective
  refine (hr.mass_bound_sharp (positive_height hp h ht hd hr)).trans (Nat.mul_le_mul_left _ ?_)
  have hs := low_plus_ext h hp ht hd (Nat.le_add_right (t+1) s)
    (light (GpFruit.radius p s ^ b) r) ?_ hr (filter_subset _ _)
  · simpa only [Nat.add_sub_cancel_left] using hs
  intro z hz
  rw [Nat.add_sub_cancel_left]
  exact (mem_filter.mp hz).2

theorem higher_rank_sharp {N C : ℕ} (h : (u+4)*N ≤ 2*(u+2)*C) (hu : u ≤ s+1) :
    N ≤ 2*(s+3)*C / (s+5) := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hm := Nat.mul_le_mul_right (s+5) h
  have hl := Nat.mul_le_mul_right C hu
  apply Nat.le_of_mul_le_mul_left _ (show 0 < u+4 by omega)
  nlinarith

theorem extended_tier_sharp (hp : 2 ≤ p) (hd : d < t) :
    Tier p b t s d (2*(s+3)) (s+5) := by
  intro e he u hu α β h
  cases t with
  | zero => omega
  | succ t =>
    apply cover (by omega) (by omega) h (by omega)
    by_cases ht : 1 ≤ t
    · obtain ⟨r,a,c,hr⟩ := finite_probe h hp ht (by omega : e ≤ t) u
      exact hr.sheet _ (higher_rank_sharp (probe_rank_sharp hp h ht (by omega) hr) hu)
    have ht0 : t = 0 := by omega
    have he0 : e = 0 := by omega
    subst t e
    apply ((Sheet.zero p _).mono (Nat.zero_le _)).congr
    intro j _
    simp [probe,crown]

theorem negative_general_sharp (hp : 2 ≤ p) (h : Regular b τ x y)
    {r u : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (ht : 1 ≤ t) (hd : d ≤ t)
    (hd₀ : PowerData (probe b (t+1+s) d τ x y) r a c)
    (ι : ℂ_[p] ≃+* ℂ) (hu : u ⊆ r) (hr : Thin ι (p^b:ℕ) u) :
    (∑ z ∈ u,c z) ≤ 2*(s+3)*(t.choose d * Small.B t s) / (s+5) := by
  let e := Fintype.equivFin (Positions (t+1+s) d)
  let _ : LinearOrder (Positions (t+1+s) d) := LinearOrder.lift' e e.injective
  let _ : LinearOrder (Option (Fin t)) :=
    LinearOrder.lift' (finSuccEquiv t).symm (finSuccEquiv t).symm.injective
  let _ : NeZero (orderOf τ) := ⟨(orderOf_pos τ).ne'⟩

  exact negative_tier hp (by simpa) h (pow_orderOf_eq_one τ) hd rfl hd₀
    (by omega) (by omega) (extended_tier_sharp hp (by omega)) ι hu hr

def reduced_sharp (q : ℝ) (t d s : ℕ) :=
  let first := 2*(s+2)*row (t+1) d s / (s+4)
  let second := 2*(s+3)*(t.choose d * Small.B t s) / (s+5)
  (first:ℝ) * Real.sqrt q^s + (second:ℝ) * (q/(q-1) * Real.sqrt q^(s+1))

def adjusted_sharp (q : ℝ) (t d s : ℕ) :=
  let first := 2*(s+2)*score (t+1) d s / (s+4)
  let second := 2*(s+3)*(t.choose d * Small.B t s) / (s+5)
  (first:ℝ) * Real.sqrt q^s + (second:ℝ) * (q/(q-1) * Real.sqrt q^(s+1))

theorem adjusted_bound_sharp (hp : 2 ≤ p) (h : Regular b τ x y) (ht : 1 ≤ t) (hd : d ≤ t) (s : ℕ)
    (hq : 10 ≤ ((p^b:ℕ):ℝ)) :
    |(probe b (t+1+s) d τ x y 1 : ℝ)| ≤ adjusted_sharp (p^b:ℕ) t d s := by
  obtain ⟨r,a,c,hr⟩ := finite_probe h hp ht hd s
  obtain ⟨ι⟩ := PhasePath.cp_equiv p
  have hg := growth_probe h ht hd s
  have hs : 0 < Real.sqrt (p^b:ℕ) := Real.sqrt_pos_of_pos (by linarith)
  have hl : (∑ z ∈ r,a z) ≤ 2*(s+2)*score (t+1) d s / (s+4) := by
    rw [Nat.le_div_iff_mul_le (by omega),mul_comm]
    exact probe_rank_sharp hp h ht hd hr
  have hc : Band ((p^b:ℕ):ℝ) (fun z => ‖ι z‖) r c
      (2*(s+3)*(t.choose d * Small.B t s) / (s+5)) := by
    intro u hu R hR
    exact negative_general_sharp hp h ht hd hr ι hu ⟨R,hR⟩
  have hi (z : ℂ_[p]) (hz : z ∈ r) : 0 < ‖ι z‖ := norm_pos_iff.mpr
    ((map_ne_zero_iff ι ι.injective).mpr (by rintro rfl;exact hr.1 hz))
  refine (hr.at_one ι).trans (add_le_add ?_ (hc.tight hq hi (pow_pos hs _).le ?_))
  · refine (mass r a _ (pow_pos hs s).le ?_).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hl) (by positivity))
    exact fun z hz ha => positive_height hp h ht hd hr ι z hz (Nat.pos_of_ne_zero ha)
  exact fun z hz ha => hr.poles ι hs hg hz (.inr ha)


lemma general_mass_sharp (hp : 2 ≤ p) (h : Regular b τ x y) (ht : 1 ≤ t) (hd : d ≤ t) (s : ℕ)
    (hq : 10 ≤ ((p^b:ℕ):ℝ)) :
    |(measured b (t+1+s) d τ x y : ℝ)| ≤ reduced_sharp (p^b:ℕ) t d s := by
  have hh := adjusted_bound_sharp hp h ht hd s hq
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
    unfold adjusted_sharp reduced_sharp
    dsimp only
    rw [← add_assoc,add_comm (((t+s).choose s):ℝ)]
    apply add_le_add_left
    refine le_trans (add_le_add (le_refl _)
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (n:=s) hq₀))) ?_
    rw [← add_mul,← Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) (by positivity)
  rw [probe_lt hd] at hh
  simpa only [adjusted_sharp,score,ite_eq_right (by omega : d+1 ≠ t+1),Nat.sub_zero,reduced_sharp] using hh

open Polynomial

theorem prog_uniform_sharp {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K p]
    {g a : K[X]} (hp : 2 ≤ p) (hq : 10 ≤ Fintype.card K) (ht : 1 ≤ t) (hd : d ≤ t)
    (hsq : Squarefree g) (he : g.natDegree = t+1) (ha : IsCoprime a g) (s : ℕ) :
    |prog (t+1+s) d g a| ≤ reduced_sharp (Fintype.card K) t d s := by
  obtain ⟨l,_,hl⟩ := FiniteField.card K p
  let _ : NeZero (l:ℕ) := ⟨l.pos.ne'⟩
  let _ : Algebra (ZMod p) K := ZMod.algebra _ _
  let f := (IsAlgClosed.lift (R:=ZMod p) : K →ₐ[ZMod p] Bar p).toRingHom
  obtain ⟨π,α,β,hi,hu,hv,hn,hw⟩ := actual_words f hl
    (show d ≤ t+1+s by omega) hsq he ha
  rw [hw,hl]
  rw [hl] at hq
  exact general_mass_sharp hp ⟨hi,hu,hv,hn⟩ ht hd s (by exact_mod_cast hq)
end Labels
end GammaProg
end

section
noncomputable section
open Finset Polynomial
open scoped Classical
namespace GammaProg.Small
open Ranks Labels
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ} {q S : ℝ}

lemma mean_room (hq : 10 ≤ q) (hs : 2 ≤ s) :
    25/18 * ((s:ℝ)+5) * (s+4) ≤ 4 * Real.sqrt q ^ (s+1) := by
  have h : 3 ≤ Real.sqrt q := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  induction s,hs using Nat.le_induction with
  | base =>
    norm_num
    linarith [show (3:ℝ)^3 ≤ Real.sqrt q ^ 3 from pow_le_pow_left₀ (by norm_num) h 3]
  | succ s hs ih =>
    rw [Nat.cast_succ,pow_succ,← mul_assoc]
    have he := mul_le_mul ih h (by norm_num) (by positivity)
    nlinarith [Nat.cast_nonneg (α:=ℝ) s]

lemma balance {A N : ℝ} (hq : 10 ≤ q) (hs : 2 ≤ s) (hw : (s:ℝ)+6 ≤ 2*q)
    (ha : 0 ≤ A) (hn : 0 ≤ N) (h : N * (s+5) ≤ 2 * (s+3) * A) :
    N * (q/(q-1) * Real.sqrt q ^ (s+1)) + 25/18 * A ≤ 2 * A * Real.sqrt q ^ (s+1) := by
  have ht : 0 < q-1 := by linarith
  have hq' : q/(q-1) ≤ ((s:ℝ)+6)/(s+4) := by
    rw [div_le_div_iff₀ ht (by positivity)]
    linarith
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hq' hn) (pow_nonneg (Real.sqrt_nonneg q) (s+1))
  rw [mul_assoc] at h₁
  apply le_trans (add_le_add_left h₁ _)
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < (s:ℝ)+5 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h
    (show 0 ≤ ((s:ℝ)+6)*Real.sqrt q ^ (s+1) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (mean_room hq hs) ha
  linarith only [h₂,h₃]

lemma reducing (hq : 10 ≤ q) (hs : 2 ≤ s) (hw : (s:ℝ)+6 ≤ 2*q) (ht : 1 ≤ t) :
    reduced_sharp q t d s + 25/18 * ((t.choose d:ℝ) * B t s) ≤ budget q (t+1+s) (t+1) d := by
  let M := 2*(s+2)*row (t+1) d s / (s+4)
  let N := 2*(s+3)*(t.choose d * B t s) / (s+5)
  have hm : M ≤ 2 * ((t+1).choose d * A t s) := by
    have ha := row_upper (m:=t+1) (by omega) d s
    rw [show 2*(t+1)-2 = 2*t by omega] at ha
    change row (t+1) d s ≤ (t+1).choose d * A t s at ha
    apply Nat.le_of_mul_le_mul_right _ (show 0 < s+4 by omega)
    have hl : M*(s+4) ≤ 2*(s+2)*row (t+1) d s := Nat.div_mul_le_self _ _
    linarith only [hl,Nat.mul_le_mul_left (2*(s+2)) ha,Nat.zero_le ((t+1).choose d * A t s)]
  have hn : N * (s+5) ≤ 2 * (s+3) * (t.choose d * B t s) := Nat.div_mul_le_self _ _
  have he := balance (s:=s) (A:=(t.choose d:ℝ) * B t s) (N:=N) hq hs hw
    (by positivity) (by positivity) (by exact_mod_cast hn)
  have hf := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hm)
    (pow_nonneg (Real.sqrt_nonneg q) s)
  push_cast at hf
  rw [budget_split (by linarith) ht]
  change M * Real.sqrt q^s + N * (q/(q-1)*Real.sqrt q^(s+1)) + _ ≤ _
  linarith only [he,hf]

lemma progress (p : ℕ) [Fact p.Prime] [CharP K p] (ht : 1 ≤ t) (hd : d ≤ t)
    (hg : g.Monic) (he : g.natDegree = t+1) (hsq : Squarefree g) (ha : IsCoprime a g)
    (hq : 10 ≤ Fintype.card K) (hs : 2 ≤ s) (hw : s+6 ≤ 2*Fintype.card K) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      budget (Fintype.card K) (t+1+s) (t+1) d := by
  have hp := prog_uniform_sharp (Fact.out : p.Prime).two_le hq ht hd hsq he ha s
  refine (abs_sub _ _).trans ((add_le_add hp (Principal.mean_bound hg he ht hd (by omega) s)).trans ?_)
  exact reducing (by exact_mod_cast hq) hs (by exact_mod_cast hw) ht
end GammaProg.Small
end
end


section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ}
open Small

def Remaining (K : Type) [Field K] [Fintype K] [DecidableEq K] :=
  ∀ {t s d : ℕ} {g a : K[X]}, Middle (Fintype.card K) t s d →
    2*Fintype.card K < s+6 → g.Monic → g.natDegree = t+1 → Squarefree g → IsCoprime a g →
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤ budget (Fintype.card K) (t+1+s) (t+1) d

lemma complete_except (hw : Remaining K) (hm : 2 ≤ m) (hn : m ≤ n) (hd : d < m)
    (hg : g ∈ mon m) (hsq : Squarefree g) (ha : IsCoprime a g) :
    |prog n d g a - mean n d g| ≤ budget (Fintype.card K) n m d := by
  by_cases hq : Fintype.card K ≤ 9
  · exact small_fields hq hm hn hd hg hsq ha
  by_cases hs : n ≤ m+1
  · exact endpoints hm hn hd hg ha hs
  obtain ⟨hmon,he⟩ := mem_mon_iff.mp hg
  obtain _|t := m
  · omega
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  have ht : 1 ≤ t := by omega
  have hdt : d ≤ t := by omega
  have hqs : 10 ≤ Fintype.card K := by omega
  have hs' : 2 ≤ s := by omega
  by_cases hz : s+6 ≤ 2*Fintype.card K
  · let p := ringChar K
    haveI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
    exact Small.progress p ht hdt hmon he hsq ha hqs hs' hz
  by_cases h : Real.sqrt (Fintype.card K)*(3*(t:ℝ)-1) ≤ 2*s+t+3
  · exact long_range ht hdt hmon he hsq ha h
  by_cases hl : Real.sqrt (Fintype.card K)^s ≤
      39/20 * Real.sqrt (Fintype.card K) * (t+1+s-d).choose (s+1)
  · exact short_wide ht hdt hmon he hl hqs hs' a
  exact hw ⟨by exact_mod_cast hqs,hs',ht,hdt,lt_of_not_ge h,lt_of_not_ge hl⟩
    (lt_of_not_ge hz) hmon he hsq ha
end GammaProg
end
end


/- Integral interpolation for the first differential. -/
section
noncomputable section
open Finset Polynomial
open scoped Classical
namespace GpFruit.Mesh

variable {R J : Type} [CommRing R] {a : J → R} {U : Finset J}

def Apart (a : J → R) := ∀ i j, i ≠ j → IsUnit (a i - a j)

def cut (a : J → R) (U : Finset J) : R[X] :=
  ∏ i ∈ U, (X - C (a i))

lemma cut_split {i : J} (hi : i ∈ U) :
    cut a U = (X - C (a i)) * cut a (U.erase i) :=
  (mul_prod_erase _ (fun j => X - C (a j)) hi).symm

lemma cut_eval {i : J} (hi : i ∈ U) : eval (a i) (cut a U) = 0 := by
  rw [cut_split hi,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul]

lemma cut_unit (ha : Apart a) {i : J} (hi : i ∉ U) :
    IsUnit (eval (a i) (cut a U)) := by
  simp only [cut,eval_prod,eval_sub,eval_X,eval_C]
  exact IsUnit.prod_iff.mpr fun j hj => ha _ _ (by rintro rfl; contradiction)

variable [IsDomain R]

lemma cut_degree (a : J → R) (U : Finset J) :
    (cut a U).natDegree = U.card := by
  rw [cut,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

lemma interpolate (ha : Apart a) (P : R[X]) (hp : P.natDegree < U.card) :
    ∃ c : U → R, P = ∑ i : U, c i • cut a (U.erase i.val) := by
  let w (i : U) := (cut_unit ha (notMem_erase i.val U)).unit
  let c (i : U) := eval (a i.val) P * (↑(w i)⁻¹ : R)
  refine ⟨c,eq_of_natDegree_lt_card_of_eval_eq _ _ (f:=fun i : U => a i.val) ?_ ?_ ?_⟩
  · intro i j h
    apply Subtype.ext
    by_contra hi
    exact (ha _ _ hi).ne_zero (sub_eq_zero.mpr h)
  · intro i
    rw [eval_finsetSum,sum_eq_single i]
    · rw [eval_smul,smul_eq_mul]
      change _ = eval (a i.val) P * (↑(w i)⁻¹ : R) * (w i : R)
      rw [mul_assoc,Units.inv_mul,mul_one]
    · intro j _ hj
      rw [eval_smul, cut_eval (mem_erase.mpr ⟨fun h => hj (Subtype.ext h.symm),i.prop⟩),smul_zero]
    · simp
  rw [Fintype.card_coe,max_lt_iff]
  refine ⟨hp,lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n:=U.card-1) _ _ ?_) (by omega)⟩
  intro i _
  exact (natDegree_smul_le _ _).trans (by rw [cut_degree,card_erase_of_mem i.prop])

end GpFruit.Mesh
end
end


/- A basis of symmetric tensors over the integral coefficient ring.
   The dual functionals evaluate at complementary subsets. -/
section
noncomputable section
open Finset Polynomial Equiv GammaProg.Word
open scoped Classical
namespace GpFruit.Mesh
variable {R J G : Type} [CommRing R] {k j : ℕ} [Fintype J] [Fintype G]

def profile (x : Fin k → J) : Sym J k :=
  ⟨bag x,by rw [bag_card,Fintype.card_fin]⟩

def strand (b : Sym J k) : Fin k → J :=
  (exists_layout (I:=Fin k) b.val (by rw [b.prop,Fintype.card_fin])).choose

lemma profile_strand (b : Sym J k) : profile (strand b) = b :=
  Subtype.ext (exists_layout (I:=Fin k) b.val (by rw [b.prop,Fintype.card_fin])).choose_spec

lemma tensor_prod {x y : Fin k → J} (h : profile x = profile y) (v : J → R) :
    ∏ i, v (x i) = ∏ i, v (y i) := by
  obtain ⟨e,he⟩ := reindex (show bag x = bag y from congrArg Subtype.val h)
  exact Fintype.prod_equiv e _ _ (fun i => congrArg v (he i).symm)

abbrev Sample (G : Type) [Fintype G] (j : ℕ) := ↥(powersetCard j (univ : Finset G))

lemma sample_card (G : Type) [Fintype G] (j : ℕ) :
    Fintype.card (Sample G j) = (Fintype.card G).choose j := by
  rw [Fintype.card_coe,card_powersetCard,card_univ]

lemma sample_size (s : Sample G j) : s.val.card = j := (mem_powersetCard.mp s.prop).2

def rest (h : Fintype.card G = k+j) (s : Sample G j) :
    Fin k ≃ ↥(univ \ s.val) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,sample_size,
      h,Nat.add_sub_cancel,Fintype.card_fin])

variable {a : G → R}
def pairValue (a : G → R) (h : Fintype.card G = k+j) (s t : Sample G j) :=
  ∏ i, eval (a (rest h s i).val) (cut a t.val)

lemma pair_off (h : Fintype.card G = k+j) {s t : Sample G j} (h' : s ≠ t) :
    pairValue a h s t = 0 := by
  have hn : ¬ t.val ⊆ s.val := fun hl => h' (Subtype.ext (eq_of_subset_of_card_le hl
    (by rw [sample_size,sample_size])).symm)
  obtain ⟨z,hz,hs⟩ := not_subset.mp hn
  obtain ⟨i,hi⟩ := (rest h s).surjective ⟨z,mem_sdiff.mpr ⟨mem_univ _,hs⟩⟩
  apply prod_eq_zero (mem_univ i)
  rw [hi]
  exact cut_eval hz

lemma pair_on (ha : Apart a) (h : Fintype.card G = k+j) (s : Sample G j) :
    IsUnit (pairValue a h s s) :=
  IsUnit.prod_iff.mpr fun i _ => cut_unit ha (mem_sdiff.mp (rest h s i).prop).2

def columns (c : Sample G j → J → R) : Matrix (Sym J k) (Sample G j) R :=
  Matrix.of fun b t => ∏ i, c t (strand b i)

def rows (P : J → R[X]) (a : G → R) (h : Fintype.card G = k+j) :
    Matrix (Sample G j) (Sym J k) R :=
  Matrix.of fun s b => ∑ x : Fin k → J, if profile x = b then
    ∏ i, eval (a (rest h s i).val) (P (x i)) else 0

lemma pairing (P : J → R[X]) (c : Sample G j → J → R)
    (hc : ∀ t, cut a t.val = ∑ l, c t l • P l)
    (h : Fintype.card G = k+j) (s t : Sample G j) :
    (rows P a h * columns (k:=k) c) s t = pairValue a h s t := by
  simp only [Matrix.mul_apply,rows,columns,Matrix.of_apply,sum_mul]
  rw [sum_comm]
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  simp only [pairValue,hc,eval_finsetSum,eval_smul,smul_eq_mul,Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  rw [tensor_prod (profile_strand (profile x)) (c t),mul_comm,← prod_mul_distrib]
end GpFruit.Mesh
end
end


section
noncomputable section
open Finset Polynomial Equiv GammaProg.Word
open scoped Classical
namespace GpFruit.Mesh
variable {R J G : Type} [CommRing R] {k j : ℕ} [Fintype J] [Fintype G]
variable {a : G → R}

lemma inverse_rows (P : J → R[X]) (c : Sample G j → J → R)
    (hc : ∀ t, cut a t.val = ∑ l, c t l • P l)
    (ha : Apart a) (h : Fintype.card G = k+j) (hj : Fintype.card J = j+1) :
    ∃ U : Matrix (Sample G j) (Sym J k) R, columns (k:=k) c * U = 1 := by
  let d (s : Sample G j) := (pair_on ha h s).unit
  let U : Matrix (Sample G j) (Sym J k) R :=
    Matrix.of fun s b => (↑(d s)⁻¹ : R) * rows P a h s b
  have e : Fintype.card (Sample G j) = Fintype.card (Sym J k) := by
    rw [sample_card,h,Sym.card_sym_eq_multichoose,hj,Nat.multichoose_eq,
      show j+1+k-1=k+j by omega,← Nat.choose_symm (show k ≤ k+j by omega),Nat.add_sub_cancel_left]
  refine ⟨U,(Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq e)).mp ?_⟩
  ext s t
  simp only [Matrix.mul_apply,U,Matrix.of_apply,mul_assoc,← mul_sum]
  rw [← Matrix.mul_apply,pairing P c hc,Matrix.one_apply]
  by_cases he : s = t
  · subst t
    rw [ite_eq_left rfl]
    exact (d s).inv_val
  rw [pair_off h he,mul_zero,ite_eq_right he]

lemma synthesize (P : J → R[X]) (c : Sample G j → J → R)
    (hc : ∀ t, cut a t.val = ∑ l, c t l • P l)
    (ha : Apart a) (h : Fintype.card G = k+j) (hj : Fintype.card J = j+1)
    (v : (Fin k → J) → R) (hv : ∀ (x : Fin k → J) (σ : Perm (Fin k)), v (x ∘ σ) = v x) :
    ∃ w : Sample G j → R, ∀ x, v x = ∑ t, w t * ∏ i, c t (x i) := by
  obtain ⟨U,hU⟩ := inverse_rows P c hc ha h hj
  let y (b : Sym J k) := v (strand b)
  refine ⟨U.mulVec y, fun x => ?_⟩
  have he : (columns (k:=k) c).mulVec (U.mulVec y) = y := by rw [Matrix.mulVec_mulVec,hU,Matrix.one_mulVec]
  have hx : y (profile x) = v x := by
    obtain ⟨σ,hσ⟩ := reindex (show bag (strand (profile x)) = bag x from
      congrArg Subtype.val (profile_strand (profile x)))
    exact (congrArg v (funext hσ).symm).trans (hv x σ)
  rw [← hx,← congrFun he (profile x)]
  simp only [Matrix.mulVec,dotProduct,columns,Matrix.of_apply]
  apply sum_congr rfl
  intro t _
  rw [tensor_prod (profile_strand (profile x)) (c t),mul_comm]

end GpFruit.Mesh
end
end


section
noncomputable section
open Finset Polynomial Equiv GammaProg.Word
open scoped Classical
namespace GpFruit.Mesh
variable {R J G I : Type} [CommRing R] {d k j : ℕ} [Fintype J] [Fintype G] [Fintype I]

def purePower (k : ℕ) (v : J → R) (x : Fin k → J) := ∏ i, v (x i)

def transfer (k : ℕ) (b : I → J → R) :
    ((Fin k → I) → R) →ₗ[R] ((Fin k → J) → R) :=
  ∑ x, (LinearMap.proj x).smulRight (fun y => ∏ i, b (x i) (y i))

lemma power_transfer (k : ℕ) (b : I → J → R) (c : I → R) :
    transfer k b (purePower k c) = purePower k (∑ i, c i • b i) := by
  funext y
  simp only [transfer,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    Pi.smul_apply,smul_eq_mul,purePower,Finset.sum_apply,Fintype.prod_sum,← prod_mul_distrib]

variable {a : G → R}

lemma test_grid (P : J → R[X]) (c : Sample G j → J → R)
    (hc : ∀ t, cut a t.val = ∑ l, c t l • P l)
    (ha : Apart a) (h : Fintype.card G = k+j) (hj : Fintype.card J = j+1)
    (W : Submodule R ((Fin k → J) → R)) (hw : ∀ t, purePower k (c t) ∈ W)
    (v : (Fin k → J) → R) (hv : ∀ (x : Fin k → J) (σ : Perm (Fin k)), v (x ∘ σ) = v x) :
    v ∈ W := by
  obtain ⟨w,hw'⟩ := synthesize P c hc ha h hj v hv
  have he : v = ∑ t, w t • purePower k (c t) := by
    funext x
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,purePower] using hw' x
  rw [he]
  exact W.sum_mem fun t _ => W.smul_mem _ (hw t)

variable [IsDomain R]

lemma plain_grid (ha : Apart a) (h : Fintype.card G = k+j)
    (W : Submodule R ((Fin k → J) → R)) (L : R[X] →ₗ[R] (J → R))
    (hw : ∀ t : Sample G j, purePower k (L (cut a t.val)) ∈ W)
    (P : R[X]) (hp : P.natDegree ≤ j) :
    purePower k (L P) ∈ W := by
  let b (i : Fin (j+1)) := (X : R[X])^i.val
  have hb (Q : R[X]) (hq : Q.natDegree ≤ j) :
      ∃ c : Fin (j+1) → R, Q = ∑ i, c i • b i := by
    refine ⟨fun i => Q.coeff i.val,?_⟩
    simp only [b,Polynomial.smul_eq_C_mul]
    rw [← Finset.sum_range (fun n => C (Q.coeff n) * X^n)]
    exact (as_sum_range_C_mul_X_pow' Q (n:=j+1) (by omega))
  obtain ⟨e,he⟩ := hb P hp
  have hc (t : Sample G j) := hb (cut a t.val) (by rw [cut_degree,sample_size])
  choose c hc using hc
  rw [he,map_sum]
  simp only [map_smul]
  rw [← power_transfer k (fun i => L (b i)) e]
  refine test_grid b c hc ha h (Fintype.card_fin _)
    (W.comap (transfer k (fun i => L (b i)))) ?_ _ ?_
  · intro t
    rw [Submodule.mem_comap,power_transfer]
    simpa only [hc,map_sum,map_smul] using hw t
  · intro x σ
    exact Fintype.prod_equiv σ _ _ (fun _ => rfl)
end GpFruit.Mesh
end
end


section
noncomputable section
open Finset Polynomial Equiv GammaProg.Word
open scoped Classical
namespace GpFruit.Mesh
variable {R J : Type} [CommRing R] {d k j t s : ℕ} [Fintype J]

abbrev Missing (D : Sample J d) := ↥((univ : Finset J) \ D.val)
abbrev Pool (D : Sample J d) (s j : ℕ) := Missing D ⊕ Fin (s+j)

def grid (D : Sample J d) (s j : ℕ) : Pool D s j → J ⊕ ℕ :=
  Sum.map Subtype.val Fin.val

lemma grid_inj (D : Sample J d) (s j : ℕ) : Function.Injective (grid D s j) := by
  rintro (x|x) (y|y) h <;> simp [grid] at h ⊢
  · exact h
  · exact Fin.ext h

lemma grid_card (D : Sample J d) (hk : d+k = Fintype.card J+s) (j : ℕ) :
    Fintype.card (Pool D s j) = k+j := by
  have he : d ≤ Fintype.card J := (sample_size D).symm.trans_le (card_le_univ D.val)
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,card_sdiff_of_subset (subset_univ _),
    card_univ,sample_size]
  omega

def lineup (D : Sample J d) : Fin d → J :=
  strand (⟨D.val.val,sample_size D⟩ : Sym J d)

lemma lineup_bag (D : Sample J d) : bag (lineup D) = D.val.val :=
  congrArg Subtype.val (profile_strand (⟨D.val.val,sample_size D⟩ : Sym J d))

lemma lineup_mem (D : Sample J d) (i : Fin d) : lineup D i ∈ D.val := by
  rw [← mem_val,← lineup_bag,bag]
  exact Multiset.mem_map.mpr ⟨i,mem_val.mpr (mem_univ _),rfl⟩

lemma arrange {x : Fin d → J} (hx : Function.Injective x) :
    ∃ D : Sample J d, ∃ σ : Perm (Fin d), x = lineup D ∘ σ := by
  let D : Sample J d := ⟨⟨bag x,(bag_nodup x).mpr hx⟩,mem_powersetCard.mpr
    ⟨subset_univ _,(bag_card x).trans (Fintype.card_fin _)⟩⟩
  obtain ⟨e,he⟩ := reindex (x:=x) (y:=lineup D) (lineup_bag D).symm
  exact ⟨D,e,(funext he).symm⟩

abbrev Nodes (J : Type) [Fintype J] (d s t : ℕ) :=
  Sample J d × (Σ j : Fin (t+1), Sample (Fin (s+j.val)) j.val)

lemma nodes_card (J : Type) [Fintype J] (d s t : ℕ) :
    Fintype.card (Nodes J d s t) ≤
    (Fintype.card J).choose d * ((t+1) * (s+t).choose t) := by
  rw [Fintype.card_prod,sample_card,Fintype.card_sigma]
  apply Nat.mul_le_mul_left
  refine le_trans (b:=∑ _ : Fin (t+1), (s+t).choose t) (sum_le_sum ?_) (by simp)
  intro i _
  rw [sample_card,Fintype.card_fin,← Nat.choose_symm (show i.val ≤ s+i.val by omega),
    Nat.add_sub_cancel,← Nat.choose_symm (show t ≤ s+t by omega),Nat.add_sub_cancel]
  exact Nat.choose_le_choose _ (by omega)

end GpFruit.Mesh
end
end


section
noncomputable section
open Finset Polynomial Equiv GammaProg.Word
open scoped Classical
namespace GpFruit.Mesh
variable {R J : Type} [CommRing R] [IsDomain R] {d k j s t : ℕ} [Fintype J]

def spare (b : ℕ → R) (s : ℕ) {j : ℕ} (T : Sample (Fin (s+j)) j) :=
  cut (fun z : Fin (s+j) => b z.val) T.val

lemma cut_factor {G : Type} [Fintype G] (a : G → R) (T : Sample G j) {i : G} (hi : i ∈ T.val) :
    ∃ P : R[X], P.natDegree < j ∧ cut a T.val = (X-C (a i))*P := by
  refine ⟨cut a (T.val.erase i),?_,cut_split hi⟩
  have hp := card_pos.mpr (show T.val.Nonempty from ⟨_,hi⟩)
  have he := sample_size T
  rw [cut_degree,card_erase_of_mem hi]
  omega

lemma grid_cut (D : Sample J d) (s : ℕ) (a : J → R) (b : ℕ → R)
    (T : Sample (Pool D s j) j) :
    (∃ i : Missing D, ∃ P : R[X], P.natDegree < j ∧
      cut (Sum.elim a b ∘ grid D s j) T.val = (X-C (a i.val))*P) ∨
    ∃ U : Sample (Fin (s+j)) j, cut (Sum.elim a b ∘ grid D s j) T.val = spare b s U := by
  by_cases h : ∃ i : Missing D, Sum.inl i ∈ T.val
  · obtain ⟨i,hi⟩ := h
    have he := cut_factor (Sum.elim a b ∘ grid D s j) T hi
    have hh : (Sum.elim a b ∘ grid D s j) (.inl i) = a i.val := rfl
    rw [hh] at he
    exact Or.inl ⟨i,he⟩
  have he : T.val.toRight.map (.inr) = T.val := by
    refine eq_of_subset_of_card_le (map_inr_subset_iff_subset_toRight.mpr (Subset.refl _)) ?_
    have hl : T.val.toLeft = ∅ :=
      eq_empty_of_forall_notMem fun i hi => h ⟨i,mem_toLeft.mp hi⟩
    rw [card_map,← card_toLeft_add_card_toRight (u:=T.val),hl,card_empty,zero_add]
  have hc := congrArg Finset.card he
  rw [card_map,sample_size] at hc
  refine Or.inr ⟨⟨T.val.toRight,mem_powersetCard.mpr ⟨subset_univ _,hc⟩⟩,?_⟩
  conv_lhs => rw [← he,cut,prod_map]
  rfl

abbrev Checks (R J : Type) [CommRing R] (d k : ℕ) :=
  (Fin d → J) → Submodule R ((Fin k → J) → R)

variable {a : J → R} {b : ℕ → R} {L : R[X] →ₗ[R] (J → R)} {W : Checks R J d k}

structure Descent (a : J → R) (L : R[X] →ₗ[R] (J → R)) (W : Checks R J d k) : Prop where
  again : ∀ x, ¬Function.Injective x → ∀ v, v ∈ W x
  move : ∀ x (σ : Perm (Fin d)) v, v ∈ W x → v ∈ W (x ∘ σ)
  drop : ∀ (x : Fin d → J) (i : J), (∀ z, x z ≠ i) → ∀ P : R[X],
    P.natDegree+1 < Fintype.card J → (∀ y, purePower k (L P) ∈ W y) →
    purePower k (L ((X-C (a i))*P)) ∈ W x

def Tests (W : Checks R J d k) (b : ℕ → R) (s t : ℕ) (L : R[X] →ₗ[R] (J → R)) :=
  ∀ z : Nodes J d s t, purePower k (L (spare b s z.2.2)) ∈ W (lineup z.1)

theorem grid_step (ht : Fintype.card J = t+1) (hw : Descent a L W) (h : Tests W b s t L)
    (hj : j ≤ t) (ih : ∀ P : R[X], P.natDegree < j → ∀ y, purePower k (L P) ∈ W y)
    (D : Sample J d) (T : Sample (Pool D s j) j) :
    purePower k (L (cut (Sum.elim a b ∘ grid D s j) T.val)) ∈ W (lineup D) := by
  rcases grid_cut D s a b T with ⟨i,P,hp,he⟩|⟨U,he⟩
  · rw [he]
    refine hw.drop _ _ ?_ P (by omega) (ih P hp)
    intro z hz
    exact (mem_sdiff.mp i.prop).2 (hz ▸ lineup_mem D z)
  rw [he]
  exact h (D,⟨⟨j,by omega⟩,U⟩)

lemma grid_apart (ha : Apart (Sum.elim a b)) (D : Sample J d) (s j : ℕ) :
    Apart (Sum.elim a b ∘ grid D s j) :=
  fun _ _ h => ha _ _ (fun he => h (grid_inj _ _ _ he))

theorem all_lower (ha : Apart (Sum.elim a b)) (hk : d+k = Fintype.card J+s)
    (ht : Fintype.card J = t+1) (hw : Descent a L W) (h : Tests W b s t L)
    (P : R[X]) (hp : P.natDegree ≤ t) (y : Fin d → J) : purePower k (L P) ∈ W y := by
  induction P using WellFounded.induction (measure (fun P : R[X] => P.natDegree)).wf generalizing y with
  | h P ih =>
    by_cases hy : Function.Injective y
    · obtain ⟨D,σ,rfl⟩ := arrange hy
      apply hw.move
      refine plain_grid (grid_apart ha D s P.natDegree) (grid_card D hk _) _ L
        (grid_step ht hw h hp ?_ D) _ le_rfl
      exact fun Q hq z => ih Q hq (hq.le.trans hp) z
    exact hw.again _ hy _

end GpFruit.Mesh
end
end


section
noncomputable section
open Finset Polynomial Equiv GammaProg.Word
open scoped Classical
namespace GpFruit.Mesh
variable {R J : Type} [CommRing R] [IsDomain R] {d k j s t : ℕ} [Fintype J]
variable {a : J → R} {b : ℕ → R} {L : R[X] →ₗ[R] (J → R)} {W : Checks R J d k}

def basic (a : J → R) (i : J) := cut a (univ.erase i)

def codec (ha : Apart a) : R[X] →ₗ[R] (J → R) :=
  LinearMap.pi (fun i => (((cut_unit ha (notMem_erase i univ)).unit⁻¹ : Rˣ) : R) •
    (aeval (a i) : R[X] →ₐ[R] R).toLinearMap)

lemma codec_apply (ha : Apart a) (P : R[X]) (i : J) :
    codec ha P i = (↑(cut_unit ha (notMem_erase i univ)).unit⁻¹ : R) * eval (a i) P := by
  simp [codec]

lemma codec_basic (ha : Apart a) (i z : J) : codec ha (basic a i) z = if i=z then 1 else 0 := by
  rw [codec_apply,basic]
  by_cases h : i = z
  · subst z
    rw [ite_eq_left rfl]
    exact (cut_unit ha (notMem_erase i univ)).unit.inv_val
  rw [ite_eq_right h, cut_eval (mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩),mul_zero]

lemma codec_sum (ha : Apart a) (P : R[X]) (hp : P.natDegree < Fintype.card J) :
    P = ∑ i, codec ha P i • basic a i := by
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ (f:=a)
    (fun i j hij => by_contra fun h => (ha i j h).ne_zero (sub_eq_zero.mpr hij)) ?_ ?_
  · intro i
    rw [eval_finsetSum,sum_eq_single i]
    · rw [eval_smul,smul_eq_mul,codec_apply,mul_right_comm]
      have he : (↑(cut_unit ha (notMem_erase i univ)).unit⁻¹ : R) * eval (a i) (basic a i) = 1 :=
        (cut_unit ha (notMem_erase i univ)).unit.inv_val
      rw [he,one_mul]
    · intro j _ hj
      rw [eval_smul,basic,cut_eval (mem_erase.mpr ⟨Ne.symm hj,mem_univ _⟩),smul_zero]
    · simp
  rw [max_lt_iff]
  refine ⟨hp,lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n:=Fintype.card J-1) _ _ ?_) (by omega)⟩
  intro i _
  exact (natDegree_smul_le _ _).trans (by rw [basic,cut_degree,card_erase_of_mem (mem_univ i),card_univ])

theorem recover (ha : Apart a) (ha' : Apart (Sum.elim a b)) (hk : d+k = Fintype.card J+s)
    (ht : Fintype.card J = t+1) (hw : Descent a (codec ha) W) (h : Tests W b s t (codec ha))
    (x : Fin d → J) (v : (Fin k → J) → R)
    (hv : ∀ (y : Fin k → J) (σ : Perm (Fin k)), v (y ∘ σ) = v y) : v ∈ W x := by
  by_cases hx : Function.Injective x
  · obtain ⟨D,σ,rfl⟩ := arrange hx
    apply hw.move
    let c := fun T : Sample (Pool D s t) t =>
      codec ha (cut (Sum.elim a b ∘ grid D s t) T.val)
    refine test_grid (basic a) c (fun T => codec_sum ha _ ?_) (grid_apart ha' D s t)
      (grid_card D hk t) ht _ ?_ v hv
    · rw [cut_degree,sample_size,ht]
      exact Nat.lt_succ_self _
    exact fun T => all_lower ha' hk ht hw h _ (by rw [cut_degree,sample_size]) _
  exact hw.again x hx v

end GpFruit.Mesh
end
end


section
noncomputable section
open Finset Polynomial GammaDwork GammaProg.RH.Toric
open scoped Classical
namespace GpFruit.Mesh
variable {p : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [DecidableEq B] [Fintype J]
variable {a : J → padicValSubring p}

theorem enlarge (ha : Apart a) : ∃ b : ℕ → padicValSubring p, Apart (Sum.elim a b) := by
  let Y := Set.range (padicRed p ∘ a)
  let Z := (padicResidueLift p) ⁻¹' Y
  have hY : Y.Finite := Set.finite_range _
  have hZ : Z.Finite := hY.preimage (padicResidueLift p).injective.injOn
  let u := hZ.infinite_compl.natEmbedding _
  let b : ℕ → padicValSubring p := fun n => ⟨teichLift p (u n).val,norm_teichLift_le_one _⟩
  have hb (n : ℕ) : padicRed p (b n) = padicResidueLift p (u n).val := padicRed_teichLift _
  have hm (i : J) (n : ℕ) : IsUnit (a i - b n) := by
    apply unit_lift
    rw [map_sub,hb]
    exact sub_ne_zero.mpr fun he => (u n).prop ⟨i,he⟩
  refine ⟨b,?_⟩
  rintro (i|m) (j|n) h
  · exact ha _ _ (fun he => h (congrArg Sum.inl he))
  · exact hm i n
  · exact neg_sub (a j) (b m) ▸ (hm j m).neg
  · apply unit_lift
    change padicRed p (b m - b n) ≠ 0
    rw [map_sub,hb,hb]
    exact sub_ne_zero.mpr fun he => h (congrArg Sum.inr
      (u.injective (Subtype.ext ((padicResidueLift p).injective he))))

def points (S : Stage p B) : Option B → padicValSubring p
  | none => 0
  | some i => S.frame.a i

lemma separated (S : Stage p B) : Apart (points S) := by
  rintro (_|i) (_|j) h
  · exact False.elim (h rfl)
  · simpa only [points,zero_sub] using (S.nodes.1 j).neg
  · simpa only [points,sub_zero] using S.nodes.1 i
  · exact S.nodes.2 i j (fun he => h (congrArg some he))

end GpFruit.Mesh
end
end


/- Read the homogeneous part of a single row at the interpolation nodes. -/
section
noncomputable section
open Finset Polynomial GammaDwork GammaProg.RH.Toric
open scoped Classical
namespace GpFruit.Mesh
open Rank Thin.Ordered Thin.Ordered.Incidence
variable {R K B : Type} [CommRing R] [IsDomain R] [Field K] [Fintype B] [DecidableEq B]

def withZero (a : B → R) : Option B → R
  | none => 0
  | some i => a i

lemma basic_eq (a : B → R) (i : Option B) :
    basic (withZero a) i = Line.coordinate a i := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero (withZero a i))
  rw [basic,← cut_split (mem_univ i),cut,Fintype.prod_option,withZero,map_zero,sub_zero]
  cases i with
  | none => simp [withZero,Line.coordinate,Line.root]
  | some i =>
    exact (Line.minor_product a i).symm

lemma eval_coord (a : B → R) (φ : R →+* K) (i z : Option B) :
    eval (φ (withZero a z)) (Line.coordinate (φ ∘ a) i) =
      φ (eval (withZero a z) (basic (withZero a) i)) := by
  rw [basic_eq,← eval_map_apply]
  cases i <;> simp [Line.coordinate,Line.root,Line.minor,Polynomial.map_prod,Function.comp_def]

variable {E : ℕ → Finset B}

lemma row_decompose (w : Model.Row E K 0)
    (hw : Model.Pure (Model.offset E 0) 0 w) :
    w = ∑ i : Option B, w (i,0) • Tate.unitVec K (i,0) := by
  change (_ : Line.Columns B →₀ K) = _
  ext ⟨z,m⟩
  rw [Finsupp.finsetSum_apply,sum_eq_single (show Option B from z)]
  · rw [Finsupp.smul_apply,smul_eq_mul,Tate.unitVec,Finsupp.single_apply]
    by_cases hm : m = 0
    · simp [hm]
    have he : w (z,m) = 0 := by
      by_contra h
      apply hm
      exact (Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_add_eq_zero_left (hw _ h))
    simp [he,hm,Ne.symm hm]
  · intro i _ hi
    simp [Tate.unitVec,Finsupp.single_apply,hi]
  · simp

lemma basic_other {J : Type} [Fintype J] (a : J → R) {i z : J} (h : i ≠ z) :
    eval (a z) (basic a i) = 0 := cut_eval (mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩)

lemma evaluate_row (a : B → R) (φ : R →+* K) (ha : Apart (withZero a))
    (w : Model.Row E K 0) (hw : Model.Pure (Model.offset E 0) 0 w) (z : Option B) :
    read (φ (withZero a z)) (0 : B → K) (Model.aug E (φ ∘ a) 0 w) =
    w (z,0) * φ (eval (withZero a z) (basic (withZero a) z)) := by
  conv_lhs => rw [row_decompose w hw]
  rw [map_sum,map_sum,sum_eq_single z]
  · rw [map_smul,map_smul,smul_eq_mul,Model.aug,Line.colAug,LinearMap.comp_apply,
      Line.change_unit,read_zero,mon_zero,one_mul,eval_coord]
  · intro i _ hi
    rw [map_smul,map_smul,smul_eq_mul,Model.aug,Line.colAug,LinearMap.comp_apply,
      Line.change_unit,read_zero,mon_zero,one_mul,eval_coord,basic_other _ hi,map_zero,mul_zero]
  · simp

end GpFruit.Mesh
end
end


section
noncomputable section
open Finset Polynomial GammaDwork GammaProg.RH.Toric
open scoped Classical
namespace GpFruit.Mesh
open Rank Thin.Ordered Thin.Ordered.Incidence Stage
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]
variable (hb : 1 ≤ Fintype.card B) (S : Stage p B)

def unitScale : Option B → (padicValSubring p)ˣ
  | none => 1
  | some i => S.frame.s i

def multiplier : Option (Option B) → (padicValSubring p)[X]
  | none => 1
  | some i => (unitScale S i : (padicValSubring p)) • (X - C (points S i))

def act : Option (Option B) → Module.End ℂ_[p] (Line.Space B ℂ_[p])
  | none => 1
  | some i => Model.axis (Sigil.alpha (padicValSubring p).subtype S) (Sigil.scales (padicValSubring p).subtype S) i

lemma read_act (x : (padicValSubring p)) (l : Option (Option B)) (r : ℕ) :
    read ((padicValSubring p).subtype x) (0 : B → ℂ_[p]) (act S l (Line.atom ℂ_[p] 0 r)) =
      (padicValSubring p).subtype (eval x (multiplier S l * X^r)) := by
  rcases l with _|(_|i)
  · simp [act,multiplier,read_atom,mon_zero]
  · simp [act,multiplier,unitScale,points,Model.axis,Line.timesX,Line.operator_atom,
      read_atom,mon_zero,pow_succ',eval_smul]
  · simp [act,multiplier,unitScale,points,Model.axis,Line.timesX,Line.operator_atom,
      read_atom,mon_zero,pow_succ',eval_smul,Sigil.alpha,Sigil.scales]
    ring

def first (B : Type) [Fintype B] (r : Fin (Fintype.card B)) : Model.Letter (Sigil.shelves B) 1 :=
  Sum.inl ⟨r.val,by simpa using r.isLt⟩

lemma law_act (j : Option (Option B)) :
    Model.RowLaw (Sigil.shelves B) (Sigil.alpha (padicValSubring p).subtype S) 0 (inked hb S (padicValSubring p).subtype 0 j) (act S j) := by
  have h := stencil_correct hb S (padicValSubring p).subtype 0 (Nat.zero_le _)
  cases j with
  | none => exact h.1
  | some i => exact h.2 i

lemma codec_cancel {J : Type} [Fintype J] {a : J → (padicValSubring p)} (ha : Apart a) (z : J) :
    (↑(cut_unit ha (notMem_erase z univ)).unit⁻¹ : (padicValSubring p)) *
      eval (a z) (basic a z) = 1 :=
  (cut_unit ha (notMem_erase z univ)).unit.inv_val

lemma ink_value (j : Option (Option B)) (r : Fin (Fintype.card B)) (z : Option B) :
    inked hb S (padicValSubring p).subtype 0 j (first B r) (z,0) =
    (padicValSubring p).subtype (codec (separated S) (multiplier S j * X^r.val) z) := by
  let w := inked hb S (padicValSubring p).subtype 0 j (first B r)
  obtain ⟨hp,he⟩ := law_act hb S j (first B r)
  have hu : Model.aug (Sigil.shelves B) (Sigil.alpha (padicValSubring p).subtype S) 0 w =
      act S j (Line.atom ℂ_[p] 0 r.val) := by
    rw [show Model.aug _ _ 0 w = _ from he]
    rw [Model.aug,Line.free_unit,Line.power_zero,one_apply_eq_self]
    rfl
  have hv := evaluate_row S.frame.a (padicValSubring p).subtype (separated S) w hp z
  have hx := congrArg (read ((padicValSubring p).subtype (points S z)) (0 : B → ℂ_[p])) hu
  rw [read_act] at hx
  rw [codec_apply,map_mul,← hx]
  change w (z,0) = _ * read ((padicValSubring p).subtype (withZero S.frame.a z)) _ (Model.aug _ ((padicValSubring p).subtype ∘ S.frame.a) 0 w)
  rw [hv,mul_left_comm,← map_mul]
  erw [codec_cancel (separated S) z,map_one,mul_one]

end GpFruit.Mesh
end
end


section
noncomputable section
open Finset MvPolynomial GammaDwork GammaProg.RH.Toric
open scoped Classical
namespace GpFruit.Mesh
open Rank Thin.Ordered Stage
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]
variable (hb : 1 ≤ Fintype.card B) (S : Stage p B)

def basisEntry (j : Option (Option B)) (r : Fin (Fintype.card B)) : Option B → (padicValSubring p) :=
  codec (separated S) (multiplier S j * Polynomial.X^r.val)

lemma group_ink (j : Option (Option B)) (r : Fin (Fintype.card B)) (z : Option B) :
    Model.group B ℂ_[p] _ (inked hb S (padicValSubring p).subtype 0 j (first B r)) z =
      C ((padicValSubring p).subtype (basisEntry S j r z)) := by
  ext m
  rw [Silent.Tate.symbol_coeff,coeff_C]
  by_cases hm : m = 0
  · subst m
    rw [ite_eq_left rfl]
    exact ink_value hb S j r z
  rw [ite_eq_right (Ne.symm hm)]
  by_contra hh
  have hn := (law_act hb S j (first B r)).1 (z,m) hh
  exact hm ((Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_add_eq_zero_left hn))

lemma lift_entry (j : Option (Option B)) (r : A → Fin (Fintype.card B)) (v : Line.Mon B)
    (z : A → Option B) (m : Line.Mon B) :
    Model.lift (Sigil.shelves B) A 0 (inked hb S (padicValSubring p).subtype 0 j)
      (Tate.unitVec ℂ_[p] (first B ∘ r,v)) (z,m) =
      if v=m then (padicValSubring p).subtype (∏ i, basisEntry S j (r i) (z i)) else 0 := by
  rw [← Silent.Tate.symbol_coeff,Model.lift_unit]
  have he : (∏ x, Model.group B ℂ_[p] (Model.Letter (Sigil.shelves B) 0)
      (inked hb S (padicValSubring p).subtype 0 j ((first B ∘ r) x)) (z x)) =
      ∏ x, C ((padicValSubring p).subtype (basisEntry S j (r x) (z x))) :=
    prod_congr rfl fun i _ => group_ink hb S j _ _
  rw [he,← map_prod,← map_prod,mul_comm,C_mul_monomial,mul_one,coeff_monomial]
end GpFruit.Mesh
end
end


/- Scalar tests on the symmetric integral lattice. -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH.Toric
open scoped Classical
namespace GpFruit.Mesh
open Stage Rank.Tate
open Rank.Line (Mon)
open Word.Slots (perm char)

abbrev Loc (d k : ℕ) := Fin d ⊕ Fin k
abbrev Ground (p d k : ℕ) [Fact p.Prime] (B : Type) :=
  Ball p ((Loc d k → Option B) × Mon B)
abbrev Meter (p d k : ℕ) [Fact p.Prime] (B : Type) :=
  Ground p d k B →L[ℂ_[p]] ℂ_[p]

variable {d k p : ℕ} [Fact p.Prime] {B : Type}

variable [Fintype B] (F : Meter p d k B) (v : Mon B)

def reading (x : Fin d → Option B) (u : (Fin k → Option B) → (padicValSubring p)) :=
  ∑ y, (padicValSubring p).subtype (u y) * F (basis p (Sum.elim x y,v))

lemma reading_add (x : Fin d → Option B) (u w : (Fin k → Option B) → (padicValSubring p)) :
    reading F v x (u+w) = reading F v x u + reading F v x w := by
  simp only [reading,Pi.add_apply,map_add,add_mul,sum_add_distrib]

lemma reading_mul (x : Fin d → Option B) (u : (Fin k → Option B) → (padicValSubring p)) (a : (padicValSubring p)) :
    reading F v x (a • u) = (padicValSubring p).subtype a * reading F v x u := by
  simp only [reading,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,mul_sum]

def allowance (r : ℝ) (hr : 0 ≤ r) : Checks (padicValSubring p) (Option B) d k :=
  fun x =>
  { carrier := {u | ‖reading F v x u‖ ≤ r}
    zero_mem' := by simp [reading,hr], add_mem' := by
      intro u w hu hw
      change ‖reading F v x (u+w)‖ ≤ r
      rw [reading_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hw)
    smul_mem' := by
      intro a u hu
      change ‖reading F v x (a • u)‖ ≤ r
      rw [reading_mul,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (show ‖(padicValSubring p).subtype a‖ ≤ 1 from a.prop)).trans hu }

def SymBound (r : ℝ) : Prop :=
  ∀ (x : Fin d → Option B) (u : (Fin k → Option B) → (padicValSubring p)),
    (∀ y (σ : Perm (Fin k)), u (y ∘ σ) = u y) → ‖reading F v x u‖ ≤ r

def Factors : Prop :=
  ∀ x, project (Equiv.refl (Loc d k)) p B 0 x = 0 → F x = 0

variable {F} {v}

lemma Factors.eq (h : Factors F) {x y : Ground p d k B} (he : project (Equiv.refl (Loc d k)) p B 0 x =
    project (Equiv.refl (Loc d k)) p B 0 y) : F x = F y := by
  rw [← sub_eq_zero,← map_sub]
  exact h _ (by erw [map_sub,he,sub_self])

lemma Factors.change (h : Factors F) (v : Mon B) (x : Fin d → Option B)
    (u : (Fin k → Option B) → (padicValSubring p)) (σ : Perm (Fin d)) (τ : Perm (Fin k)) :
    (char ℂ_[p] (σ.symm,τ.symm)) * (∑ y, (padicValSubring p).subtype (u y) * F (basis p (Sum.elim (x ∘ σ) (y ∘ τ),v))) =
      reading F v x u := by
  rw [mul_sum,reading]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_left_comm]
  congr 1
  let g := (σ.symm,τ.symm)
  have he : Sum.elim (x ∘ σ) (y ∘ τ) =
      Sum.elim x y ∘ (perm (Equiv.refl (Loc d k)) g).symm := by
    funext i
    cases i <;> rfl
  rw [he,← smul_eq_mul,← map_smul]
  exact h.eq (proj_point (Equiv.refl (Loc d k)) g ((Sum.elim x y,v) : Tiles (Loc d k) B 0))

lemma Factors.again (h : Factors F) {x : Fin d → Option B} (hx : ¬ Function.Injective x)
    (u : (Fin k → Option B) → (padicValSubring p)) : reading F v x u = 0 := by
  unfold Function.Injective at hx
  push Not at hx
  obtain ⟨i,j,he,hn⟩ := hx
  have hp := h.change v x u (swap i j) 1
  have hh : x ∘ swap i j = x := by
    funext z
    by_cases hi : z = i
    · simp [hi,he]
    by_cases hj : z = j
    · simp [hj,he]
    simp [swap_apply_of_ne_of_ne hi hj]
  rw [hh,char] at hp
  simp only [Equiv.symm_swap,Perm.sign_swap hn,Units.val_neg,Units.val_one,Int.cast_neg,
    Int.cast_one,neg_mul,one_mul,Perm.coe_one,Function.comp_id] at hp
  change -reading F v x u = reading F v x u at hp
  linear_combination -hp/2

lemma Factors.move (h : Factors F) (x : Fin d → Option B)
    (u : (Fin k → Option B) → (padicValSubring p)) (σ : Perm (Fin d)) :
    ‖reading F v (x ∘ σ) u‖ = ‖reading F v x u‖ := by
  have hp := congrArg norm (h.change v x u σ 1)
  have hv := Word.Slots.char_sq ℂ_[p] (σ.symm,(1 : Perm (Fin k)).symm)
  have he := congrArg norm hv
  rw [norm_mul,norm_one] at he
  rw [norm_mul,show ‖char ℂ_[p] (σ.symm,(1 : Perm (Fin k)).symm)‖ = 1 from
    by nlinarith [norm_nonneg (char ℂ_[p] (σ.symm,(1 : Perm (Fin k)).symm))],one_mul] at hp
  exact hp

end GpFruit.Mesh
end
end


section
noncomputable section
open Finset Equiv Polynomial GammaDwork GammaProg.RH.Toric
open scoped Classical
namespace GpFruit.Mesh
open Stage Rank.Tate
open Rank.Line (Mon)
variable {d k p : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable (S : Stage p B) (v : Mon B)

def layer (p : ℕ) [Fact p.Prime] (v : Mon B) (c : (Loc d k → Option B) → (padicValSubring p)) : Ground p d k B :=
  ∑ z, (padicValSubring p).subtype (c z) • basis p (z,v)

def mixed (S : Stage p B) (v : Mon B) (P : Loc d k → (padicValSubring p)[X]) :=
  layer p v (fun z : Loc d k → Option B => ∏ i, codec (separated S) (P i) (z i))

def tile (k : ℕ) (f : Fin d → (padicValSubring p)[X]) (P : (padicValSubring p)[X]) : Loc d k → (padicValSubring p)[X] :=
  Sum.elim f (fun _ => P)

lemma layer_image (F : Meter p d k B) (c : (Loc d k → Option B) → (padicValSubring p)) :
    F (layer p v c) = ∑ x : Fin d → Option B, ∑ y : Fin k → Option B,
      (padicValSubring p).subtype (c (Sum.elim x y)) * F (basis p (Sum.elim x y,v)) := by
  simp only [layer,map_sum,map_smul,smul_eq_mul]
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin d) (Fin k) (Option B)).symm,
    Fintype.sum_prod_type]
  rfl

lemma mixed_image (F : Meter p d k B) (f : Fin d → (padicValSubring p)[X]) (P : (padicValSubring p)[X]) :
    F (mixed S v (tile k f P)) = ∑ x, (padicValSubring p).subtype (∏ i, codec (separated S) (f i) (x i)) *
      reading F v x (purePower k (codec (separated S) P)) := by
  rw [mixed,layer_image]
  simp only [Fintype.prod_sum_type,tile,Sum.elim_inl,Sum.elim_inr,map_mul,reading,purePower,
    mul_sum,mul_assoc]

lemma column_image (F : Meter p d k B) (x : Fin d → Option B) (P : (padicValSubring p)[X]) :
    F (mixed S v (tile k (basic (points S) ∘ x) P)) =
      reading F v x (purePower k (codec (separated S) P)) := by
  rw [mixed_image,sum_eq_single x]
  · simp [codec_basic]
  · intro y _ hy
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm hy)
    rw [prod_eq_zero (mem_univ i) (by rw [Function.comp_apply,codec_basic,ite_eq_right hi]),
      map_zero,zero_mul]
  · simp

lemma mixed_bound (F : Meter p d k B) (f : Fin d → (padicValSubring p)[X]) (P : (padicValSubring p)[X]) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ y, purePower k (codec (separated S) P) ∈ allowance F v r hr y) :
    ‖F (mixed S v (tile k f P))‖ ≤ r := by
  rw [mixed_image]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr ?_
  intro x _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (show
    ‖(padicValSubring p).subtype (∏ i, codec (separated S) (f i) (x i))‖ ≤ 1 from (∏ i, codec (separated S) (f i) (x i)).prop)).trans (h x)

def Divides (F : Meter p d k B) (r : ℝ) : Prop :=
  ∀ i : Option B, ∀ f : Fin d → (padicValSubring p)[X], ∀ P : (padicValSubring p)[X],
    (∀ z, (tile k f P z).natDegree < Fintype.card B) →
    ‖F (mixed S v (tile k f P))‖ ≤ r →
    ‖F (mixed S v (fun z => (X-C (points S i)) * tile k f P z))‖ ≤ r

lemma cut_out {J : Type} [Fintype J] (a : J → (padicValSubring p)) (i j : J) (h : j ≠ i) :
    ∃ P : (padicValSubring p)[X], P.natDegree + 1 < Fintype.card J ∧ basic a j = (X-C (a i))*P := by
  have hi : i ∈ (univ : Finset J).erase j := mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩
  refine ⟨cut a ((univ.erase j).erase i),?_,cut_split hi⟩
  have hh := card_pos.mpr (show (univ.erase j).Nonempty from ⟨i,hi⟩)
  rw [cut_degree,card_erase_of_mem hi,card_erase_of_mem (mem_univ j),card_univ]
  rw [card_erase_of_mem (mem_univ j),card_univ] at hh
  omega

theorem descends {F : Meter p d k B} {r : ℝ} (hr : 0 ≤ r)
    (hf : Factors F) (he : Divides S v F r) :
    Descent (points S) (codec (separated S)) (allowance F v r hr) := by
  constructor
  · intro x hx w
    change ‖reading F v x w‖ ≤ r
    rw [hf.again hx,norm_zero]
    exact hr
  · intro x σ w hw
    change ‖reading F v (x ∘ σ) w‖ ≤ r
    rw [hf.move]
    exact hw
  intro x i hi P hp hu
  have hc (j : Fin d) := cut_out (points S) i (x j) (hi j)
  choose f hd hh using hc
  have hlow (z : Loc d k) : (tile k f P z).natDegree < Fintype.card B := by
    cases z with
    | inl l => simpa [tile] using hd l
    | inr l => simpa [tile] using hp
  have h := he i f P hlow (mixed_bound S v F f P hr hu)
  have ht : (fun z => (X-C (points S i)) * tile k f P z) =
      tile k (basic (points S) ∘ x) ((X-C (points S i))*P) := by
    funext z
    cases z with
    | inl j => exact (hh j).symm
    | inr _ => rfl
  rw [ht,column_image] at h
  exact h
end GpFruit.Mesh
end
end


section
noncomputable section
open Finset Equiv Polynomial GammaDwork GammaProg.RH.Toric
open scoped Classical
namespace GpFruit.Mesh
open Stage Rank.Tate
open Rank.Line (Mon)
variable {d k p t s : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable (S : Stage p B) (v : Mon B)

def sample (S : Stage p B) (b : ℕ → (padicValSubring p)) (k : ℕ) (v : Mon B) (z : Nodes (Option B) d s t) :=
  mixed S v (tile k (basic (points S) ∘ lineup z.1) (spare b s z.2.2))

theorem sufficient {F : Meter p d k B} {r : ℝ} (hr : 0 ≤ r)
    (hf : Factors F) (he : Divides S v F r)
    {b : ℕ → (padicValSubring p)} (hb : Apart (Sum.elim (points S) b))
    (hk : d+k = Fintype.card (Option B)+s) (ht : Fintype.card B = t)
    (hw : ∀ z : Nodes (Option B) d s t, ‖F (sample S b k v z)‖ ≤ r) :
    SymBound F v r := by
  have hn : Tests (allowance F v r hr) b s t (codec (separated S)) := by
    intro z
    have h := hw z
    rw [sample,column_image] at h
    exact h
  exact recover (separated S) hb hk (by rw [Fintype.card_option,ht]) (descends S v hr hf he) hn
end GpFruit.Mesh
end
end


section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH.Toric
open scoped Classical
namespace GpFruit.Mesh
open Rank.Tate
open Rank.Line (Mon)
open Silent.Tate (Coeffs reorder)
open Raw.Canonical (rate rate_pos rate_lt_one)

variable {p d k : ℕ} [Fact p.Prime] {B E A J : Type}

lemma reorder_at (σ : Perm A) (x : Coeffs p (A → E) J) (z : A → E) (m : J →₀ ℕ) :
    reorder σ x (z,m) = x (z ∘ σ,m) := by
  have h : (WeightedC0.coordCLM (z,m)).comp
      (reorder σ : Coeffs p (A → E) J →L[ℂ_[p]] Coeffs p (A → E) J) =
      WeightedC0.coordCLM (z ∘ σ,m) := by
    apply Silent.Tate.ext_basis
    intro y n
    simp only [ContinuousLinearMap.comp_apply,Silent.Tate.reorder_basis,
      WeightedC0.coordCLM_apply,Silent.Tate.basis_apply]
    have he : z = y ∘ σ.symm ↔ z ∘ σ = y := by
      constructor
      · rintro rfl
        funext i
        simp
      · rintro rfl
        funext i
        simp
    simp only [he]
  exact DFunLike.congr_fun h x

def roll (d : ℕ) (σ : Perm (Fin k)) : Perm (Loc d k) :=
  Equiv.sumCongr (Equiv.refl _) σ

def Still (x : Coeffs p (Loc d k → E) J) : Prop :=
  ∀ σ : Perm (Fin k), reorder (roll d σ) x = x

lemma Still.at_word {x : Coeffs p (Loc d k → E) J} (h : Still x)
    (u : Fin d → E) (w : Fin k → E) (σ : Perm (Fin k)) (m : J →₀ ℕ) :
    x (Sum.elim u (w ∘ σ),m) = x (Sum.elim u w,m) := by
  have he : Sum.elim u (w ∘ σ) = Sum.elim u w ∘ roll d σ := by
    funext i
    cases i <;> rfl
  rw [he,← reorder_at,h σ]

lemma Still.sub {x y : Coeffs p (Loc d k → E) J} (hx : Still x) (hy : Still y) : Still (x-y) :=
  fun σ => by rw [map_sub,hx σ,hy σ]

lemma Still.scale {x : Coeffs p (Loc d k → E) J} (hx : Still x) (c : ℂ_[p]) : Still (c • x) :=
  fun σ => by rw [map_smul,hx σ]

variable [Fintype B] {F : Meter p d k B}

lemma sum_level (x : Ground p d k B) (F : Meter p d k B) :
    F x = ∑' v : Mon B, ∑ w : Fin d → Option B, ∑ y : Fin k → Option B,
      x (Sum.elim w y,v) * F (basis p (Sum.elim w y,v)) := by
  have h : HasSum (fun i : (Loc d k → Option B) × Mon B => x i * F (basis p i)) (F x) := by
    have he := (hasSum_points x).map F F.continuous
    simpa only [Function.comp_def,map_smul,smul_eq_mul,
      basis] using he
  have h1 := (Equiv.prodComm (Mon B) (Loc d k → Option B)).hasSum_iff.mpr h
  have h2 := h1.prod_fiberwise (fun v => hasSum_fintype _)
  refine h2.tsum_eq.symm.trans ?_
  apply tsum_congr
  intro v
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin d) (Fin k) (Option B)).symm,
    Fintype.sum_prod_type]
  rfl

lemma bound_level (x : Ground p d k B) (hx : Still x) (v : Mon B) {r : ℝ} (hv : SymBound F v r)
    (a : ℕ) (ha : ∀ w : Loc d k → Option B, ‖x (w,v)‖ ≤ rate p ^ a)
    (w : Fin d → Option B) :
    ‖∑ y : Fin k → Option B, x (Sum.elim w y,v) * F (basis p (Sum.elim w y,v))‖ ≤
      rate p ^ a * r := by
  let c := (p:ℂ_[p])^a
  have hc : ‖c‖ = rate p ^ a := by rw [show c = _ from rfl,norm_pow,norm_p_padicComplex];rfl
  have hp := (pow_pos (rate_pos p) a)
  have hn : c ≠ 0 := norm_pos_iff.mp (hc.symm ▸ hp)
  let u : (Fin k → Option B) → (padicValSubring p) := fun y =>
    ⟨x (Sum.elim w y,v)/c, by
      rw [mem_padicValSubring,norm_div,hc,div_le_one hp]
      exact ha _⟩
  have hu (y : Fin k → Option B) (σ : Perm (Fin k)) : u (y ∘ σ) = u y := by
    apply Subtype.ext
    exact congrArg (· / c) (hx.at_word _ _ _ _)
  have hh := mul_le_mul_of_nonneg_left (hv w u hu) (norm_nonneg c)
  rw [← norm_mul,hc,reading,mul_sum] at hh
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_))) hh
  intro y _
  rw [← mul_assoc]
  exact congrArg (· * F (basis p (Sum.elim w y,v))) (mul_div_cancel₀ _ hn).symm
end GpFruit.Mesh
end
end


section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH.Toric
open scoped Classical
namespace GpFruit.Mesh
open Rank.Tate
open Rank.Line (Mon)
open Raw.Canonical (rate rate_pos rate_lt_one)
variable {p d k : ℕ} [Fact p.Prime] {B : Type} [Fintype B] {F : Meter p d k B}
variable {M N : ℝ} {h H : ℕ}

lemma entire {r : ℝ} (hr : 0 ≤ r) (x : Ground p d k B) (hx : Still x)
    (hw : ∀ v : Mon B, ∃ a : ℕ, ∃ c : ℝ, SymBound F v c ∧
      (∀ w, ‖x (w,v)‖ ≤ rate p ^ a) ∧ rate p ^ a * c ≤ r) : ‖F x‖ ≤ r := by
  rw [sum_level]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hr fun v => ?_
  obtain ⟨a,c,hv,hx',hc⟩ := hw v
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun w _ => ?_
  exact (bound_level x hx v hv a hx' w).trans hc

def cushion (p : ℕ) (N M : ℝ) (H h : ℕ) := max N (rate p ^ (H-h)*M)

def toll (h t : ℕ) := if h = t then 1 else t-h

def Spill (h : ℕ) (x : Ground p d k B) : Prop :=
  Still x ∧ ∀ v w, ‖x (w,v)‖ ≤ rate p ^ toll h v.degree

lemma cushion_step (hM : 0 ≤ M) (hN : 0 ≤ N) {t T : ℕ}
    (ha : H-h ≤ toll h t + (T-t)) :
    rate p ^ toll h t * cushion p N M T t ≤ cushion p N M H h := by
  have hu : rate p ^ toll h t ≤ 1 := pow_le_one₀ (rate_pos p).le (rate_lt_one p).le
  unfold cushion
  rw [mul_max_of_nonneg _ _ (pow_nonneg (rate_pos p).le _)]
  refine max_le_max (mul_le_of_le_one_left hN hu) ?_
  rw [← mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le ha) hM

lemma attain (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hi : ∀ v, SymBound F v M)
    (hs : ∀ T ≤ H, ∀ v, v.degree < T →
      (∀ x, Spill v.degree x → ‖F x‖ ≤ cushion p N M T v.degree) →
      SymBound F v (cushion p N M T v.degree)) :
    ∀ v, SymBound F v (cushion p N M H v.degree) := by
  induction H with
  | zero =>
    intro v x u hu
    exact (hi v x u hu).trans (le_max_of_le_right (by simp))
  | succ H ih =>
    have prev := ih (fun T ht => hs T (by omega))
    intro v
    suffices ∀ n, H+1-v.degree = n → SymBound F v (cushion p N M (H+1) v.degree) from
      this _ rfl
    intro n
    induction n using Nat.strong_induction_on generalizing v with
    | ind n hh =>
      intro he
      by_cases hl : v.degree < H+1
      · refine hs _ le_rfl v hl (fun x hx => entire (le_max_of_le_left hN) x hx.1 ?_)
        intro w
        by_cases hg : v.degree < w.degree
        · exact ⟨_,_,hh (H+1-w.degree) (by omega) w rfl,hx.2 w,cushion_step hM hN
            (by rw [toll,ite_eq_right hg.ne];omega)⟩
        exact ⟨_,_,prev w,hx.2 w,cushion_step hM hN (by unfold toll;split <;> omega)⟩
      intro x u hu
      exact (hi v x u hu).trans (le_max_of_le_right (by rw [Nat.sub_eq_zero_of_le (by omega),pow_zero,one_mul]))

lemma uptake (hM : 0 ≤ M) (hN : 0 ≤ N)
    (h : ∀ v, SymBound F v (cushion p N M H v.degree))
    (x : Ground p d k B) (hx : Still x) (he : ∀ v w, ‖x (w,v)‖ ≤ rate p ^ v.degree) :
    ‖F x‖ ≤ max N (rate p ^ H * M) := by
  refine entire (le_max_of_le_left hN) x hx (fun v => ⟨_,_,h v,he v,?_⟩)
  rw [cushion,mul_max_of_nonneg _ _ (pow_nonneg (rate_pos p).le _)]
  refine max_le_max (mul_le_of_le_one_left hN (pow_le_one₀ (rate_pos p).le (rate_lt_one p).le)) ?_
  rw [← mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by omega)) hM
end GpFruit.Mesh
end
end


section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH.Toric
open scoped Classical
namespace GpFruit.Mesh
open Stage Rank.Tate
open Rank.Line (Mon)
open Raw.Canonical (rate rate_pos rate_lt_one Tilt Near)
open Nuclear.Cube.Bridge (pack pack_apply measure)
open Silent.Tate (tilt_cross near_cross)

variable {p d k : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)

def raw (j : Option (Option B)) : Maps p A B 1 0 :=
  Drift.allRows A (Drift.translate p j)
    (correctedStep hb S (Nat.succ_le_succ (Nat.zero_le _)) j)

lemma raw_tilt (j : Option (Option B)) :
    Tilt (Stage.weight A B 1) (Stage.weight A B 0) 0 (raw A hb S j) := by
  let f := Drift.translate p j
  exact tilt_cross A f.perm f.hp f.hd (correction hb S (Nat.succ_le_succ (Nat.zero_le _)) j).tilt

lemma raw_near (j : Option (Option B)) : Near (raw A hb S j) (startM A hb S j) := by
  let f := Drift.translate p j
  have ht : 0+1 ≤ Fintype.card B+1 := Nat.succ_le_succ (Nat.zero_le _)
  have h := (correction hb S ht j).tilt.norm
  exact near_cross A f.perm f.hp f.hd h (step_norm hb S ht j) (correction hb S ht j).near

lemma weight_one (r : A → Fin (Fintype.card B)) (v : Mon B) :
    Stage.weight A B 1 (first B ∘ r,v) = v.degree := by
  change (∑ _ : A, 0) + v.degree = _
  simp

lemma weight_zero (z : A → Option B) (m : Mon B) :
    Stage.weight A B 0 (z,m) = m.degree := by
  change (∑ _ : A, 0) + m.degree = _
  simp

lemma model_top (j : Option (Option B)) (r : A → Fin (Fintype.card B))
    (v : Mon B) (z : A → Option B) (m : Mon B) (h : v.degree ≤ m.degree) :
    startM A hb S j (basis p (first B ∘ r,v)) (z,m) =
    if v=m then (padicValSubring p).subtype (∏ i, basisEntry S j (r i) (z i)) else 0 := by
  have hw : measure B A 1 (first B ∘ r,v) ≤ measure B A 0 (z,m) := by
    change Stage.weight A B 1 _ ≤ Stage.weight A B 0 _
    erw [weight_one A r v,weight_zero A z m]
    exact h
  have he := part_low A hb S j (first B ∘ r,v) (z,m) hw
  erw [WeightedC0.sub_apply,pack_apply,sub_eq_zero,lift_entry] at he
  exact he.symm

lemma raw_error (j : Option (Option B)) (r : A → Fin (Fintype.card B))
    (v : Mon B) (z : A → Option B) (m : Mon B) :
    ‖raw A hb S j (basis p (first B ∘ r,v)) (z,m) -
      (if v=m then (padicValSubring p).subtype (∏ i, basisEntry S j (r i) (z i)) else 0)‖ ≤
        rate p ^ toll v.degree m.degree := by
  by_cases he : v.degree = m.degree
  · rw [toll,ite_eq_left he,pow_one,← model_top A hb S _ _ _ _ _ he.le]
    exact (raw_near A hb S j).coeff _ _
  have hn : v ≠ m := fun h => he (congrArg Finsupp.degree h)
  rw [ite_eq_right hn,sub_zero,toll,ite_eq_right he]
  have ht := raw_tilt A hb S j (first B ∘ r,v) (z,m)
  rw [weight_one,weight_zero,add_zero] at ht
  exact ht
end GpFruit.Mesh
end
end


section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH.Toric Polynomial
open scoped Classical
namespace GpFruit.Mesh
open Stage Rank.Tate
open Rank.Line (Mon)
open Raw.Canonical (rate rate_pos rate_lt_one)
open Silent.Tate (reorder reorder_basis)
variable {p d k : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable (hb : 1 ≤ Fintype.card B) (S : Stage p B)
variable (v : Mon B)

abbrev Picks (d k : ℕ) (B : Type) [Fintype B] := Loc d k → Fin (Fintype.card B)
abbrev FrameOf (p d k : ℕ) [Fact p.Prime] (B : Type) [Fintype B] :=
  Loc d k → Fin (Fintype.card B) → (padicValSubring p)

def source (c : FrameOf p d k B) (r : Picks d k B) := ∏ i, c i (r i)

def pin (p : ℕ) [Fact p.Prime] (v : Mon B) (r : Picks d k B) : Sheet p (Loc d k) B 1 :=
  basis p (first B ∘ r,v)

def seed (v : Mon B) (c : FrameOf p d k B) : Sheet p (Loc d k) B 1 :=
  ∑ r : Picks d k B, (padicValSubring p).subtype (source c r) • pin p v r

def reply (j : Option (Option B)) (c : FrameOf p d k B) :=
  layer p v (fun z : Loc d k → Option B =>
    ∑ r : Picks d k B, source c r * ∏ i, basisEntry S j (r i) (z i))

lemma layer_apply (c : (Loc d k → Option B) → (padicValSubring p)) (z : Loc d k → Option B) (m : Mon B) :
    layer p v c (z,m) = if v=m then (padicValSubring p).subtype (c z) else 0 := by
  rw [layer,WeightedC0.sum_apply,sum_eq_single z]
  · simp [WeightedC0.smul_apply,basis_apply,eq_comm (a:=m)]
  · intro i _ hi
    simp [WeightedC0.smul_apply,basis_apply,Ne.symm hi]
  · simp

def actual (j : Option (Option B)) :
    Sheet p (Loc d k) B 1 →L[ℂ_[p]] Ground p d k B := raw (Loc d k) hb S j

lemma entry_diff (j : Option (Option B)) (c : FrameOf p d k B) (z : Loc d k → Option B)
    (m : Mon B) :
    ‖(actual hb S j (seed v c) - reply S v j c) (z,m)‖ ≤
      rate p ^ toll v.degree m.degree := by
  rw [WeightedC0.sub_apply,reply,layer_apply,seed,map_sum,WeightedC0.sum_apply,map_sum]
  simp only [map_smul,WeightedC0.smul_apply,map_mul]
  by_cases hm : v = m
  · subst m
    rw [ite_eq_left rfl,← sum_sub_distrib]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg (rate_pos p).le _)
    intro r _
    rw [← mul_sub,norm_mul]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (show ‖(padicValSubring p).subtype (source c r)‖ ≤ 1 from (source c r).prop))
    have hh := raw_error (Loc d k) hb S j r v z v
    rw [ite_eq_left rfl] at hh
    exact hh
  rw [ite_eq_right hm,sub_zero]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg (rate_pos p).le _)
  intro r _
  rw [norm_mul]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (show ‖(padicValSubring p).subtype (source c r)‖ ≤ 1 from (source c r).prop))
  have hh := raw_error (Loc d k) hb S j r v z m
  rw [ite_eq_right hm,sub_zero] at hh
  exact hh

def assembled (c : FrameOf p d k B) (i : Loc d k) : (padicValSubring p)[X] :=
  ∑ l, c i l • X^l.val

lemma reply_eq (j : Option (Option B)) (c : FrameOf p d k B) :
    reply S v j c = mixed S v (fun i => multiplier S j * assembled c i) := by
  unfold reply mixed
  apply congrArg (layer p v)
  funext z
  simp only [assembled,mul_sum,mul_smul_comm,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Fintype.prod_sum,prod_mul_distrib,source,basisEntry]
end GpFruit.Mesh
end
end


section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH.Toric Polynomial
open scoped Classical
namespace GpFruit.Mesh
open Stage Rank.Tate
open Rank.Line (Mon)
open Silent.Tate (reorder)
variable {p d k : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable (hb : 1 ≤ Fintype.card B) (S : Stage p B) (v : Mon B)

lemma mixed_still (P : Loc d k → (padicValSubring p)[X])
    (hp : ∀ (σ : Perm (Fin k)) i, P (roll d σ i) = P i) : Still (mixed S v P) := by
  intro σ
  apply WeightedC0.ext
  rintro ⟨z,m⟩
  rw [reorder_at,mixed,layer_apply,layer_apply]
  have he : (∏ i, codec (separated S) (P i) ((z ∘ roll d σ) i)) =
      ∏ i, codec (separated S) (P i) (z i) :=
    Fintype.prod_equiv (roll d σ) _ _ (fun i => by rw [hp];rfl)
  rw [he]

lemma pin_roll (r : Picks d k B) (σ : Perm (Fin k)) :
    reorder (roll d σ) (pin p v r) = pin p v (r ∘ (roll d σ).symm) :=
  reorder_point _ _

lemma seed_still (c : FrameOf p d k B) (hc : ∀ (σ : Perm (Fin k)) i, c (roll d σ i) = c i) :
    Still (seed v c) := by
  intro σ
  rw [seed,map_sum]
  let e := (roll d σ).arrowCongr (Equiv.refl (Fin (Fintype.card B)))
  apply Fintype.sum_equiv e
  intro r
  have he : source c r = source c (e r) := by
    apply Fintype.prod_equiv (roll d σ)
    intro i
    rw [hc]
    exact congrArg (c i) (congrArg r ((roll d σ).symm_apply_apply i).symm)
  rw [map_smul,pin_roll,he]
  rfl

lemma actual_still (j : Option (Option B)) {x : Sheet p (Loc d k) B 1} (hx : Still x) :
    Still (actual hb S j x) := by
  intro σ
  change reorder (roll d σ) (raw (Loc d k) hb S j x) = raw (Loc d k) hb S j x
  unfold raw
  rw [← ContinuousLinearMap.comp_apply,Drift.allRows_reorder _ _
    (lane_var hb S (Nat.succ_le_succ (Nat.zero_le _)) j),ContinuousLinearMap.comp_apply,hx σ]

def recipe (P : Loc d k → (padicValSubring p)[X]) : FrameOf p d k B :=
  fun i l => (P i).coeff l.val

lemma perform (P : Loc d k → (padicValSubring p)[X]) (hp : ∀ z, (P z).natDegree < Fintype.card B) :
    assembled (recipe (B:=B) P) = P := by
  funext z
  simp only [assembled,recipe,Polynomial.smul_eq_C_mul]
  rw [← Finset.sum_range (fun n => C ((P z).coeff n) * X^n)]
  exact (as_sum_range_C_mul_X_pow' _ (hp z)).symm

theorem residual (P : Loc d k → (padicValSubring p)[X]) (hp : ∀ z, (P z).natDegree < Fintype.card B)
    (hs : ∀ (σ : Perm (Fin k)) i, P (roll d σ i) = P i) (j : Option (Option B)) :
    Spill v.degree (actual hb S j (seed v (recipe (B:=B) P)) -
      mixed S v (fun i => multiplier S j * P i)) := by
  constructor
  · apply Still.sub
    · exact actual_still hb S j (seed_still v (recipe (B:=B) P) (fun σ i =>
      funext fun l => congrArg (fun Q : (padicValSubring p)[X] => Q.coeff l.val) (hs σ i)))
    exact mixed_still S v _ (fun σ i => by rw [hs])
  intro m z
  have h := entry_diff hb S v j (recipe (B:=B) P) z m
  rw [reply_eq,perform P hp] at h
  exact h
end GpFruit.Mesh
end
end


section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH.Toric Polynomial
open scoped Classical
namespace GpFruit.Mesh
open Stage Rank.Tate
open Rank.Line (Mon)
variable {p d k : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable (hb : 1 ≤ Fintype.card B) (S : Stage p B) (v : Mon B) {F : Meter p d k B}

def Kills (F : Meter p d k B) : Prop :=
  ∀ i x, F (Stage.diff (Loc d k) hb S 0 i x) = 0

lemma kill_actual (hf : Factors F) (he : Kills hb S F)
    (i : Option B) (x : Sheet p (Loc d k) B 1) :
    F (actual hb S (some i) x) = S.scalar i * F (actual hb S none x) := by
  have hh (j : Option (Option B)) : F (actual hb S j x) =
      F (lane (Loc d k) hb S (Nat.succ_le_succ (Nat.zero_le _)) j x) :=
    hf.eq (project_trim (t:=0) (B:=B) (Equiv.refl (Loc d k)) (raw (Loc d k) hb S j x)).symm
  rw [hh,hh]
  have h := he i x
  erw [diff_apply _ _ _ (Nat.succ_le_succ (Nat.zero_le _)),map_sub,map_smul,
    sub_eq_zero,smul_eq_mul] at h
  exact h

lemma mixed_smul (P : Loc d k → (padicValSubring p)[X]) (a : (padicValSubring p)) :
    mixed S v (fun i => a • P i) = (padicValSubring p).subtype (∏ _ : Loc d k, a) • mixed S v P := by
  simp only [mixed,layer,smul_sum,map_smul,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,
    map_mul,smul_smul]

lemma unit_norm (u : (padicValSubring p)ˣ) : ‖(padicValSubring p).subtype (u:(padicValSubring p))‖ = 1 := by
  have h := congrArg norm (congrArg (padicValSubring p).subtype u.val_inv)
  rw [map_mul,map_one,norm_mul,norm_one] at h
  refine le_antisymm u.val.prop ?_
  calc
    1 = ‖(padicValSubring p).subtype (u:(padicValSubring p))‖ * ‖(padicValSubring p).subtype (↑u⁻¹:(padicValSubring p))‖ := h.symm
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (show ‖(padicValSubring p).subtype (↑u⁻¹:(padicValSubring p))‖ ≤ 1 from u.inv.prop)

lemma mixed_unit (P : Loc d k → (padicValSubring p)[X]) (u : (padicValSubring p)ˣ) :
    ‖F (mixed S v (fun i => (u:(padicValSubring p)) • P i))‖ = ‖F (mixed S v P)‖ := by
  rw [mixed_smul,map_smul,norm_smul,map_prod,norm_prod]
  simp only [unit_norm,prod_const_one,one_mul]

lemma bound_transfer {x y : ℂ_[p]} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖x-y‖ ≤ r) : ‖y‖ ≤ r := by
  rw [← sub_sub_cancel x y]
  exact (norm_sub_le_max_padicComplex _ _).trans (max_le hx hy)

lemma reduction {r : ℝ} (hf : Factors F) (he : Kills hb S F)
    (hr : ∀ x, Spill v.degree x → ‖F x‖ ≤ r) : Divides S v F r := by
  intro i f P hp hP
  let Q := tile k f P
  let x := seed v (recipe (B:=B) Q)
  have hs (σ : Perm (Fin k)) (z : Loc d k) : Q (roll d σ z) = Q z := by
    cases z <;> rfl
  have ha (j : Option (Option B)) : ‖F (actual hb S j x) -
      F (mixed S v (fun z => multiplier S j * Q z))‖ ≤ r := by
    rw [← map_sub]
    exact hr _ (residual hb S v Q hp hs j)
  have hz := ha none
  simp only [multiplier,one_mul] at hz
  have hn : ‖F (actual hb S none x)‖ ≤ r :=
    bound_transfer hP ((norm_sub_rev _ _).trans_le hz)
  have ho : ‖F (actual hb S (some i) x)‖ ≤ r := by
    rw [kill_actual hb S hf he,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (S.scalar_le i)).trans hn
  have hu := bound_transfer ho (ha (some i))
  simp only [multiplier,smul_mul_assoc] at hu
  rw [mixed_unit] at hu
  exact hu
end GpFruit.Mesh
end
end


section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH.Toric
open scoped Classical
namespace GpFruit.Mesh
open Stage Rank.Tate
open Rank.Line (Mon)
open Raw.Canonical (rate rate_pos)
variable {d k p h s t : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable {S : Stage p B} {F : Meter p d k B} {M N : ℝ}

def IntegralSym (x : Ground p d k B) := Still x ∧ ‖x‖ ≤ 1

lemma layer_int (v : Mon B) (c : (Loc d k → Option B) → (padicValSubring p))
    (hc : ∀ (σ : Perm (Fin k)) z, c (z ∘ roll d σ) = c z) :
    IntegralSym (layer p v c) := by
  constructor
  · intro σ
    apply WeightedC0.ext
    rintro ⟨z,m⟩
    rw [reorder_at,layer_apply,layer_apply,hc]
  apply (WeightedC0.norm_le_iff zero_le_one).mpr
  rintro ⟨z,m⟩
  rw [layer_apply,PosReal.one_val,mul_one]
  split
  · exact (c z).prop
  · simp

lemma initial (ha : ∀ x, IntegralSym x → ‖F x‖ ≤ M) (v : Mon B) :
    SymBound F v M := by
  intro x u hu
  let c : (Loc d k → Option B) → (padicValSubring p) :=
    fun z => if z ∘ Sum.inl = x then u (z ∘ Sum.inr) else 0
  have hc (σ : Perm (Fin k)) (z : Loc d k → Option B) : c (z ∘ roll d σ) = c z := by
    unfold c
    change (if z ∘ Sum.inl = x then u ((z ∘ Sum.inr) ∘ σ) else 0) = _
    rw [hu]
  have h := ha _ (layer_int v c hc)
  rw [layer_image,sum_eq_single x] at h
  · simpa [c,Function.comp_def,reading] using h
  · intro y _ hy
    exact sum_eq_zero fun z _ => by simp [c,Function.comp_def,hy]
  · simp

abbrev TestIndex (B : Type) [Fintype B] (d s t h : ℕ) :=
  (Σ j : Fin (h+1), Sym (Option B) j.val) × Nodes (Option B) d s t

def count (t d s h : ℕ) :=
  (h+(t+1)).choose (t+1) * ((t+1).choose d * (t+s+1).choose (s+1))

lemma exact_size (B : Type) [Fintype B] (ht : Fintype.card B = t) (d s h : ℕ) :
    Fintype.card (TestIndex B d s t h) = count t d s h := by
  simp only [TestIndex,Nodes,Fintype.card_prod,Fintype.card_sigma,sample_card,
    Sym.card_sym_eq_multichoose,Fintype.card_fin,Fintype.card_option,ht]
  rw [Fin.sum_univ_eq_sum_range (fun j => (t+1).multichoose j),
    Nat.sum_range_multichoose,Fin.sum_univ_eq_sum_range (fun j => (s+j).choose j)]
  have he (j : ℕ) : (s+j).choose j = (j+s).choose s := by
    rw [add_comm,← Nat.choose_symm (show j ≤ j+s by omega),Nat.add_sub_cancel_left]
  simp only [he,Nat.sum_range_add_choose,count]

def examples (S : Stage p B) (b : ℕ → (padicValSubring p)) (k : ℕ) (a : TestIndex B d s t h) :=
  sample S b k (Rank.Line.exponent _ _ a.1.2).val a.2

lemma examples_int (b : ℕ → (padicValSubring p)) (a : TestIndex B d s t h) :
    IntegralSym (examples S b k a) := by
  refine ⟨mixed_still _ _ _ ?_,?_⟩
  · intro σ i
    cases i <;> rfl
  unfold examples sample mixed layer
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one ?_
  intro z _
  rw [norm_smul,basis_norm,mul_one]
  exact (show ∀ a : padicValSubring p, ‖(padicValSubring p).subtype a‖ ≤ 1 from fun a => a.prop) _

theorem propagate (hb : 1 ≤ Fintype.card B) (ht : Fintype.card B = t)
    (hk : d+k = Fintype.card (Option B)+s) {b : ℕ → (padicValSubring p)} (ha : Apart (Sum.elim (points S) b))
    (hf : Factors F) (he : Kills hb S F)
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hm : ∀ x, IntegralSym x → ‖F x‖ ≤ M)
    (hn : ∀ a : TestIndex B d s t h, ‖F (examples S b k a)‖ ≤ N)
    (x : Ground p d k B) (hx : Still x) (hc : ∀ v w, ‖x (w,v)‖ ≤ rate p ^ v.degree) :
    ‖F x‖ ≤ max N (rate p ^ (h+1) * M) := by
  refine uptake hM hN (attain hM hN (initial hm) ?_) x hx hc
  intro T hT v hv hh
  refine sufficient S v (le_max_of_le_left hN) hf (reduction hb S v hf he hh) ha hk ht ?_
  intro z
  let j : Fin (h+1) := ⟨v.degree,hv.trans_le hT⟩
  let y := (Rank.Line.exponent (Option B) j.val).symm ⟨v,rfl⟩
  have hy := hn (⟨j,y⟩,z)
  simp only [examples,y,Equiv.apply_symm_apply] at hy
  exact le_max_of_le_left hy

end GpFruit.Mesh
end
end


end
