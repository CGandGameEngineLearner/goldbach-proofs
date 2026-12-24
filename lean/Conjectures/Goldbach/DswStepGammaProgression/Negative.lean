import Conjectures.Goldbach.DswStepGammaProgression.Conjugacy
import Conjectures.Goldbach.DswStepGammaProgression.PowerPeak

/- Sheets -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime]
variable {s : Finset ℂ_[p]} {a b : ℂ_[p] → ℕ} {T U : ℕ → ℤ} {z : ℂ_[p]}
variable {R S : ℝ} {n m : ℕ}

structure Reserve (a : ℂ_[p] → ℕ) (n : ℕ) : Prop where
  fixed : ∀ σ : ℂ_[p] ≃+* ℂ_[p], ∀ z, a (σ z) = a z
  total : ∀ r : Finset ℂ_[p], (∑ x ∈ r,a x) ≤ n

def Major (z : ℂ_[p]) (W : ℕ → ℂ_[p]) (n : ℕ) : Prop :=
  ∃ d : ℤ, Value z W d ∧ d ≤ n

lemma Major.congr {X Y : ℕ → ℂ_[p]} (h : Major z X n) (he : ∀ j, 1 ≤ j → X j = Y j) :
    Major z Y n := by
  obtain ⟨d,hd,hl⟩ := h
  exact ⟨d,hd.congr he,hl⟩

def Sheet (p : ℕ) [Fact p.Prime] (R : ℝ) (T : ℕ → ℤ) (n : ℕ) :=
  ∃ a : ℂ_[p] → ℕ, Reserve a n ∧ ∀ z c : ℂ_[p], z ≠ 0 → c ≠ 0 →
    1 < ‖z/c‖ * R → Major z (fun j => c^j*(T j:ℂ_[p])) (a (z/c))

namespace Sheet
lemma zero (p : ℕ) [Fact p.Prime] (R : ℝ) : Sheet p R (fun _ => 0) 0 := by
  refine ⟨fun _ => 0,⟨fun _ _ => rfl,fun _ => by simp⟩,fun z c _ _ _ => ⟨0,?_,by simp⟩⟩
  simpa only [Int.cast_zero,mul_zero] using Value.zero z

lemma mono (h : Sheet p R T n) (hl : n ≤ m) : Sheet p R T m := by
  obtain ⟨a,ha,ht⟩ := h
  exact ⟨a,⟨ha.fixed,fun u => (ha.total _).trans hl⟩,ht⟩

lemma congr (h : Sheet p R T n) (he : ∀ j, 1 ≤ j → T j = U j) : Sheet p R U n := by
  obtain ⟨a,ha,ht⟩ := h
  refine ⟨a,ha,fun z c hz hc hr => (ht z c hz hc hr).congr (fun j hj => ?_)⟩
  rw [he j hj]

lemma add (h : Sheet p R T n) (k : Sheet p R U m) : Sheet p R (fun j => T j + U j) (n+m) := by
  obtain ⟨a,ha,ht⟩ := h
  obtain ⟨b,hb,hu⟩ := k
  refine ⟨fun x => a x + b x,⟨fun σ x => by rw [ha.fixed,hb.fixed],?_⟩,?_⟩
  · intro u
    rw [sum_add_distrib]
    exact Nat.add_le_add (ha.total _) (hb.total _)
  intro z c hz hc hr
  obtain ⟨d,hd,hl⟩ := ht z c hz hc hr
  obtain ⟨e,he,hk⟩ := hu z c hz hc hr
  exact ⟨d+e,(hd.add he).congr fun j _ => by rw [Int.cast_add,mul_add],by rw [Nat.cast_add];exact add_le_add hl hk⟩

lemma sum {ι : Type} (u : Finset ι) {W : ι → ℕ → ℤ} {v : ι → ℕ}
    (h : ∀ i ∈ u, Sheet p R (W i) (v i)) :
    Sheet p R (fun j => ∑ i ∈ u, W i j) (∑ i ∈ u,v i) := by
  induction u using Finset.induction_on with
  | empty => simp only [sum_empty];exact zero p R
  | @insert i u hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun y hy => h y (mem_insert_of_mem hy)))

lemma scale (h : Sheet p R T n) (q : ℤ) (hq : (q:ℂ_[p]) ≠ 0)
    (hl : ‖(q:ℂ_[p])‖ * S ≤ R) : Sheet p S (fun j => q^j * T j) n := by
  obtain ⟨a,ha,ht⟩ := h
  let f (x : ℂ_[p]) := x/q
  have hi : Function.Injective f := fun _ _ he => (div_left_inj₀ hq).mp he
  refine ⟨a ∘ f,⟨?_,?_⟩,?_⟩
  · intro σ z
    simpa only [Function.comp_apply,f,map_div₀,map_intCast] using ha.fixed σ (z/q)
  · intro u
    simpa only [sum_image hi.injOn,Function.comp_apply] using ha.total (u.image f)
  intro z c hz hc hs
  have hr : 1 < ‖z / (c*q)‖ * R := by
    rw [← div_div, norm_div,div_mul_eq_mul_div,lt_div_iff₀ (norm_pos_iff.mpr hq),
      one_mul]
    have hd := mul_le_mul_of_nonneg_left hl (norm_nonneg (z/c))
    refine lt_of_lt_of_le ?_ hd
    rw [mul_left_comm,← mul_assoc]
    exact (lt_mul_of_one_lt_right (norm_pos_iff.mpr hq) hs).trans_eq (mul_assoc _ _ _).symm
  have hv := ht z (c*q) hz (mul_ne_zero hc hq) hr
  simp only [Function.comp_apply,f,div_div]
  exact hv.congr (fun j _ => by rw [mul_pow,Int.cast_mul,Int.cast_pow,mul_assoc])

end Sheet

lemma PowerData.sheet (h : PowerData T s a b) (R : ℝ) (ha : ∑ x ∈ s,a x ≤ n) :
    Sheet p R T n := by
  refine ⟨massAt s a,⟨fun σ x => (h.mass_stable σ x).1,?_⟩,fun z c hz hc _ => ?_⟩
  · intro u
    simp only [massAt,← sum_filter]
    exact (sum_le_sum_of_subset (fun x hx => (mem_filter.mp hx).2)).trans ha
  exact ⟨_,h.value hc hz,sub_le_self _ (Int.natCast_nonneg _)⟩

lemma PowerData.outside (h : PowerData T s a b) : Sheet p 1 T 0 := by
  refine ⟨fun _ => 0,⟨fun _ _ => rfl,fun _ => by simp⟩,fun z c hz hc hl => ⟨_,h.value hc hz,?_⟩⟩
  rw [mul_one] at hl
  have ha : massAt s a (z/c) = 0 := by
    unfold massAt
    split
    · rename_i hm
      by_contra hn
      exact hl.not_ge (integral_norm_le_one (h.integral hm (.inl hn)))
    rfl
  rw [diffAt,ha]
  omega
end Freq
end GammaProg
end
end

/- Walk -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime]
variable {s : Finset ℂ_[p]} {a b : ℂ_[p] → ℕ} {T U : ℕ → ℤ} {z : ℂ_[p]}
variable {R S : ℝ} {n m : ℕ}

open Filter Topology
variable {q : ℂ_[p]} {A B : Block p}

def Difference (q : ℂ_[p]) (A B : Block p) (T : ℕ → ℤ) :=
  ∀ j, 1 ≤ j → (1 - q^j) * (A.trace j - B.trace j) = (T j:ℂ_[p])

lemma Difference.bound (h : Difference q A B T) (hz : z ≠ 0)
    (hc : Major z (fun j => (T j:ℂ_[p])) n) :
    signedCount A B z ≤ signedCount A B (z/q) + n := by
  obtain ⟨d,hd,hn⟩ := hc
  have hx := (value_block A B hz).sub (dilated_block A B q hz)
  have hy := hd.congr (U:=fun j => (A.trace j-B.trace j)-q^j*(A.trace j-B.trace j))
    (fun j hj => by rw [← h j hj,sub_mul,one_mul])
  have he := hx.unique hz hy
  omega

lemma walk_window (hr : 1 < ‖z‖ * R) (hq : ‖q‖ < 1) (h0 : q ≠ 0) (k : ℕ) :
    1 < ‖z/q^k‖ * R := by
  rw [norm_div,norm_pow,div_mul_eq_mul_div,lt_div_iff₀ (pow_pos (norm_pos_iff.mpr h0) _),one_mul]
  exact (pow_le_one₀ (norm_nonneg _) hq.le).trans_lt hr

lemma walk_estimate (h : Difference q A B T)
    (ha : ∀ w : ℂ_[p], w ≠ 0 → 1 < ‖w‖ * R → Major w (fun j => (T j:ℂ_[p])) (a w))
    (hr : 1 < ‖z‖ * R) (hq : ‖q‖ < 1) (h0 : q ≠ 0) (hz : z ≠ 0) (k : ℕ) :
    signedCount A B z ≤ signedCount A B (z/q^k) + ↑(∑ i ∈ range k,a (z/q^i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := div_ne_zero hz (pow_ne_zero k h0)
    have hu := h.bound hh (ha _ hh (walk_window hr hq h0 k))
    rw [div_div,← pow_succ] at hu
    rw [sum_range_succ,Nat.cast_add]
    omega

lemma Sheet.walk (hs : Sheet p R T n) (h : Difference q A B T) (hq : ‖q‖ < 1) (h0 : q ≠ 0) :
    ∃ a : ℂ_[p] → ℕ, Reserve a n ∧ ∀ z : ℂ_[p], z ≠ 0 → 1 < ‖z‖*R →
      ∀ᶠ k : ℕ in atTop, A.dim z⁻¹ - B.dim z⁻¹ ≤ ∑ i ∈ range k,a (z/q^i) := by
  obtain ⟨a,ha,hc⟩ := hs
  have hu (w : ℂ_[p]) (hw : w ≠ 0) (hr : 1 < ‖w‖ * R) :
      Major w (fun j => (T j:ℂ_[p])) (a w) := by
    simpa only [div_one,one_pow,one_mul] using hc w 1 hw one_ne_zero (by rwa [div_one])
  refine ⟨a,ha,fun z hz hr => ?_⟩
  filter_upwards [count_eventually A B hq h0 hz] with k hk
  have he := walk_estimate h hu hr hq h0 hz k
  rw [hk,signedCount] at he
  omega

variable {ι : ℂ_[p] ≃+* ℂ} {D : ℕ} [NeZero D] {L : ℝ}
def apart (ι : ℂ_[p] ≃+* ℂ) (q : ℂ_[p]) (u : Finset ℂ_[p]) :=
  ∀ x ∈ u, ∀ y ∈ u, ‖ι y‖ < ‖ι q‖ * ‖ι x‖

lemma Thin.distinct (h : Thin ι L s) (he : ‖ι q‖ = L^D) :
    apart ι q (s.image (fun z => z^D)) := by
  obtain ⟨R,hR⟩ := h
  intro x hx y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  rw [map_pow,norm_pow,map_pow,norm_pow,he,← mul_pow]
  exact pow_lt_pow_left₀ ((hR w hw).1.trans_lt (hR z hz).2) (norm_nonneg _) (NeZero.ne D)

lemma apart.unique_index (h : apart ι q s) (h0 : q ≠ 0) (hq : 1 ≤ ‖ι q‖)
    {x y : ℂ_[p]} (hx : x ∈ s) (hy : y ∈ s) {i j : ℕ} (he : x/q^i = y/q^j) :
    j ≤ i := by
  by_contra! hlt
  have hs : y = x*q^(j-i) := by
    rw [eq_comm,div_eq_div_iff (pow_ne_zero _ h0) (pow_ne_zero _ h0)] at he
    apply mul_right_cancel₀ (pow_ne_zero i h0)
    rw [he,mul_assoc,← pow_add,Nat.sub_add_cancel hlt.le]
  have hh := h _ hx _ hy
  rw [hs,map_mul,map_pow,norm_mul,norm_pow,mul_comm] at hh
  exact hh.not_ge (mul_le_mul_of_nonneg_right (le_self_pow₀ hq (by omega)) (norm_nonneg _))

lemma Reserve.shifts (ha : Reserve a n) (h : apart ι q s) (h0 : q ≠ 0)
    (hq : 1 ≤ ‖ι q‖) (k : ℕ) : ∑ x ∈ s, ∑ i ∈ range k, a (x/q^i) ≤ n := by
  let f : ℂ_[p] × ℕ → ℂ_[p] := fun v => v.1 / q^v.2
  have hi : Set.InjOn f (↑(s ×ˢ range k)) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    have hx' := (mem_product.mp hx).1
    have hy' := (mem_product.mp hy).1
    change x/q^i = y/q^j at he
    obtain rfl := le_antisymm (h.unique_index h0 hq hy' hx' he.symm)
      (h.unique_index h0 hq hx' hy' he)
    exact Prod.ext ((div_left_inj₀ (pow_ne_zero _ h0)).mp he) rfl
  have hs := ha.total ((s ×ˢ range k).image f)
  rw [sum_image hi,sum_product] at hs
  exact hs

lemma Reserve.combine (ha : Reserve a n) (h : apart ι q s) (h0 : q ≠ 0)
    (hq : 1 ≤ ‖ι q‖) (c : ℂ_[p] → ℕ)
    (hc : ∀ z ∈ s, ∀ᶠ k : ℕ in atTop, c z ≤ ∑ i ∈ range k, a (z/q^i)) :
    ∑ z ∈ s,c z ≤ n := by
  have hs : ∀ᶠ k : ℕ in atTop, ∀ z ∈ s, c z ≤ ∑ i ∈ range k, a (z/q^i) :=
    (eventually_all_finite s.finite_toSet).mpr hc
  obtain ⟨k,hk⟩ := hs.exists
  exact (sum_le_sum hk).trans (ha.shifts h h0 hq k)
end Freq
end GammaProg
end
end

/- Through -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime]
variable {s : Finset ℂ_[p]} {a b : ℂ_[p] → ℕ} {T U : ℕ → ℤ} {z : ℂ_[p]}
variable {R S : ℝ} {n m : ℕ}

open Filter Topology
variable {q : ℂ_[p]} {A B : Block p}

variable {ι : ℂ_[p] ≃+* ℂ} {D : ℕ} [NeZero D] {L : ℝ}
variable {u : Finset ℂ_[p]} {c : ℂ_[p] → ℕ} {l t : ℕ} [NeZero l]

omit [NeZero D] in
lemma reserve_fiber (h : PowerData T s a b) (hc : Reserve c n)
    (hq : ∀ σ : ℂ_[p] ≃+* ℂ_[p], σ q = q)
    (hd : u ⊆ s) (hu : ∀ x ∈ u,x^D = z)
    (σ : ℂ_[p] ≃+* ℂ_[p])
    (hk : ∀ v : Finset ℂ_[p], v ⊆ s → (∀ x ∈ v,x^D = σ z) →
      ∀ᶠ k : ℕ in atTop, ∑ w ∈ v,b w ≤ ∑ i ∈ range k,c (σ z/q^i)) :
    ∀ᶠ k : ℕ in atTop, ∑ w ∈ u,b w ≤ ∑ i ∈ range k,c (z/q^i) := by
  let v := u.filter fun x => b x ≠ 0
  have hv (x) (hx : x ∈ v) : σ x ∈ s := (h.active (hd (mem_filter.mp hx).1)
    (.inr (mem_filter.mp hx).2) σ).1
  have hm : v.image σ ⊆ s := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hv x hx
  have hu' (x) (hx : x ∈ v.image σ) : x^D = σ z := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    rw [← map_pow,hu w (mem_filter.mp hw).1]
  have he : ∑ w ∈ u,b w = ∑ w ∈ v.image σ,b w := by
    rw [sum_image σ.injective.injOn,← sum_filter_ne_zero]
    refine sum_congr rfl fun x hx => ?_
    have hj := (h.mass_stable σ x).2
    rw [massAt,massAt,ite_eq_left (hv x hx),ite_eq_left (hd (mem_filter.mp hx).1)] at hj
    exact hj.symm
  filter_upwards [hk _ hm hu'] with k hh
  rw [he]
  refine hh.trans_eq (sum_congr rfl (fun i _ => ?_))
  simpa only [map_div₀,map_pow,hq] using hc.fixed σ (z/q^i)

lemma Reserve.through (hc : Reserve c n) (h : PowerData T s a b)
    (hg : Orbit.Growth (Real.sqrt (p^l:ℕ)) t T)
    (hq : ∀ σ : ℂ_[p] ≃+* ℂ_[p], σ q = q)
    (hq' : ‖ι q‖ = L^D) (hq1 : 1 ≤ ‖ι q‖) (h0 : q ≠ 0)
    (hk : ∀ z, Labels.Limited p (l*D) t z → ∀ v : Finset ℂ_[p], v ⊆ s →
      (∀ x ∈ v,x^D = z) →
      ∀ᶠ k : ℕ in atTop, ∑ w ∈ v,b w ≤ ∑ i ∈ range k,c (z/q^i))
    (hu : u ⊆ s) (hr : Thin ι L u) : (∑ w ∈ u,b w) ≤ n := by
  let f (x : ℂ_[p]) := x^D
  have hm : ∀ w ∈ u,f w ∈ u.image f := fun _ hw => mem_image_of_mem f hw
  rw [← sum_fiberwise_of_maps_to hm]
  apply hc.combine (hr.distinct hq') h0 hq1
  intro z _
  let v := u.filter fun w => f w = z
  have hl : v ⊆ s := (filter_subset _ _).trans hu
  have hd (x) (hx : x ∈ v) : x^D = z := (mem_filter.mp hx).2
  by_cases hy : ∃ x ∈ v,b x ≠ 0
  · obtain ⟨x,hx,hb⟩ := hy
    obtain ⟨σ,hσ⟩ := h.some_low (hl hx) (.inr hb) hg ι
    have hh : Labels.Limited p (l*D) t (σ z) := by
      rw [Labels.Limited,← hd x hx,map_pow,norm_pow,pow_mul,← mul_pow]
      exact one_lt_pow₀ hσ (NeZero.ne D)
    exact reserve_fiber h hc hq hl hd σ (hk _ hh)
  push Not at hy
  exact Eventually.of_forall fun k => by rw [sum_eq_zero hy];exact Nat.zero_le _
end Freq
end GammaProg
end
end

/- Negative -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GpFruit.Nuclear.Cube GammaProg.Pins
variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]
variable {D : ℕ} [NeZero D]

def packet (l k d : ℕ) [NeZero l] (x y : Fin (t+1) → Bar p) (j : ℕ) : ℤ :=
  ∑ i ∈ range (k+1), ((((p^l:ℕ):ℤ)^i)^j *
    signal l (k-i+d) d 1 (tail x) (advanced x y i) j +
  if d = 0 then 0 else
    (((p^l:ℕ):ℤ)^(i+1))^j * signal l (k-i+(d-1)) (d-1) 1 (tail x)
      (advanced x y (i+1)) j)

variable (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y)
variable (hD : τ^D = 1)

theorem differ (hd : d < n) :
    Difference ((p:ℂ_[p])^(b*D)) (endpoint n d hp ht h hD).odd (endpoint n d hp ht h hD).even
      (packet (b*D) (n-d) d x y) := by
  intro j hj
  let _ : NeZero j := ⟨Nat.ne_of_gt hj⟩
  have he := endpoint_trace hp ht h hD hd j
  dsimp only at he
  rw [band_signal,Nat.cast_pow,pow_mul (p:ℂ_[p]) (b*D) j] at he
  exact he

omit [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))] in
lemma norm_power (p l : ℕ) [Fact p.Prime] [NeZero l] :
    ‖(p:ℂ_[p])^l‖ < 1 ∧ (p:ℂ_[p])^l ≠ 0 := by
  have h1 : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp : ‖(p:ℂ_[p])‖ < 1 := by rw [norm_p_padicComplex];exact inv_lt_one_of_one_lt₀ h1
  rw [norm_pow]
  exact ⟨pow_lt_one₀ (norm_nonneg _) hp (NeZero.ne l),pow_ne_zero _
    (by exact_mod_cast (Fact.out : p.Prime).ne_zero)⟩

include hp ht h hD in
theorem negative {r u : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} {N : ℕ}
    (hd : d < t) (hn : t+1 ≤ n) (hd₀ : PowerData (signal b n d τ x y) r a c)
    (hs : Sheet p (GpFruit.radius p (n-(t+1)) ^ (b*D)) (packet (b*D) (n-d) d x y) N)
    (ι : ℂ_[p] ≃+* ℂ) (hu : u ⊆ r) (hr : Thin ι (p^b:ℕ) u) :
    (∑ z ∈ u,c z) ≤ N := by
  obtain ⟨hq,h0⟩ := norm_power p (b*D)
  obtain ⟨f,hf,hv⟩ := hs.walk (differ (n:=n) (d:=d) hp ht h hD (by omega)) hq h0
  have he : ‖ι ((p:ℂ_[p])^(b*D))‖ = ((p^b:ℕ):ℝ)^D := by
    rw [map_pow,map_natCast,norm_pow,Complex.norm_natCast,Nat.cast_pow,pow_mul]
  have h1 : 1 ≤ ‖ι ((p:ℂ_[p])^(b*D))‖ := by
    rw [he]
    exact one_le_pow₀ (Nat.one_le_cast.mpr (pow_pos (Fact.out : p.Prime).pos _))
  have hg : Orbit.Growth (Real.sqrt (p^b:ℕ)) (n-(t+1)) (signal b n d τ x y) := by
    simpa only [Nat.add_sub_of_le hn] using h.growth (by omega) (by omega : d < t+1) (n-(t+1))
  refine hf.through hd₀ hg (fun σ => by rw [map_pow,map_natCast]) he h1 h0 ?_ hu hr
  intro w hw v hv' hu'
  exact (hv w hw.ne hw).mono fun k hk =>
    (low_minus hp ht h hD hd hn w hw v hu' hd₀ hv').trans hk
end Labels
end GammaProg
end
end
