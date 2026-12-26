import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U47
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger048 for the common LinnikFiveUnconditional environment.

/- BlueWheel -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open KcDev.SingularWheel (twin twin_pos twin_le_one C2 C2_pos C2_tail_bound S Sq
  goldbachCoprimeCount goldbachCoprimeCount_eq_card goldbachCoprimeCount_prime
  goldbachCoprimeCount_prod_primes totient_prod_primes goldbachUnitSet mem_goldbachUnitSet)
variable {p z : ℕ} {U : Finset ℕ}

def ground (q : ℕ) := (wheel q.factorial).primeFactors
def ringSize (q : ℕ) := ∏ p ∈ ground q, p
def rates (q : ℕ) (h : ℕ) := Sq (ringSize q) h

lemma ground_pr (p : ℕ) (hp : p ∈ ground q) : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
lemma ground_low : q.primesLE ⊆ ground q := by
  intro p hp
  obtain ⟨hl,hr⟩ := Nat.mem_primesLE.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hr,wheel_dvd hr hl,(wheel_pos (Nat.factorial_pos _)).ne'⟩
lemma ground_two (hq : 2 ≤ q) : 2 ∈ ground q :=
  ground_low (Nat.mem_primesLE.mpr ⟨hq,Nat.prime_two⟩)
lemma ring_pos (q : ℕ) : 0 < ringSize q := prod_pos fun p hp => (ground_pr p hp).pos
lemma ring_dvd (q : ℕ) : ringSize q ∣ wheel q.factorial := Nat.prod_primeFactors_dvd _

lemma rates_bound (q : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ h, 0 ≤ rates q h) ∧ ∀ h, rates q h ≤ A := by
  exact ⟨_,by positivity,fun h => by unfold rates Sq;positivity,
    fun h => KcDev.SingularWheel.Sq_le_ratio _ h (ring_pos q)⟩

theorem rates_high (hq : 2 ≤ q) (hh : Even h) (hn : 0 < h) :
    rates q h ≤ exp (4/(q:ℝ)) * S h := by
  have ht : ∏ p ∈ oddpart (ground q), twin p ≤ exp (4/(q:ℝ)) * C2 := by
    refine le_trans ?_ ((div_le_iff₀ C2_pos).mp (C2_tail_bound hq).2)
    exact prod_le_prod_of_subset_of_le_one₀ (filter_subset_filter _ ground_low)
      (fun p _ => (twin_pos p).le) (fun p _ _ => twin_le_one p)
  have hu : (oddpart (ground q)).filter (· ∣ h) ⊆ oddpart h.primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨ground_pr _ hp,hd,hn.ne'⟩,hp'⟩
  have hr := prod_le_prod_of_subset_of_one_le₀ (f:=ratio) hu
    (fun _ hi => zero_le_one.trans (ratio_ge (mem_filter.mp (hu hi)).2))
    (fun _ hi _ => ratio_ge (mem_filter.mp hi).2)
  rw [rates,ringSize,product_euler ground_pr (ground_two hq) hh]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)) hr
    (prod_nonneg fun _ hi => zero_le_one.trans (ratio_ge (mem_filter.mp (hu hi)).2))
    (by have := C2_pos; positivity)).trans_eq ?_
  change _ = exp _ * (2*C2*∏ p ∈ oddpart h.primeFactors, ratio p)
  ring

end
end Linnik2.Blue

end

/- BlueFloor -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open KcDev.SingularWheel (twin twin_pos twin_le_one C2 C2_pos C2_tail_bound S Sq
  goldbachCoprimeCount goldbachCoprimeCount_eq_card goldbachCoprimeCount_prime
  goldbachCoprimeCount_prod_primes totient_prod_primes goldbachUnitSet mem_goldbachUnitSet)
variable {p z : ℕ} {U : Finset ℕ}

lemma S_low (h : ℕ) : 2*C2 ≤ S h := by
  have hc := C2_pos
  change 2*C2 ≤ 2*C2*∏ p ∈ oddpart h.primeFactors, ratio p
  exact le_mul_of_one_le_right (by positivity) (one_le_prod₀ (fun p hp =>
    ratio_ge (mem_filter.mp hp).2))

lemma S_mass (hl : 324 ≤ l) : (l:ℝ)^4 * (C2/81) ≤ 4 * sides l S := by
  let F := fun _ : ℕ => (1:ℝ)
  have h₀ := floor_mass (l:=l) (by omega)
  have h₁ := sides_ge (l:=l) (F:=F) (A:=1) (fun _ => zero_le_one) (fun _ => le_rfl) zero_le_one
  have h₂ : (l:ℝ)^4 * (1/162) ≤ 4*sides l F := by
    have hb := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ (l:ℝ)^4 by positivity)
    have hc : (324:ℝ) ≤ l := by exact_mod_cast hl
    unfold F at *
    linarith only [hb,h₁,mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ (l:ℝ)^3)]
  have h₃ : 2 * C2 * sides l F ≤ sides l S := by
    rw [sides,sides,mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [show F (change p.1 p.2) = 1 from rfl,mul_one]
    exact S_low _
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ C2_pos.le]

lemma rate_mass (hq : 2 ≤ q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ l : ℕ, (l:ℝ)^4 * score l (rates q) ≤
      exp (4/(q:ℝ)) * (4*sides l S) + 2*(l:ℝ)^3*A := by
  obtain ⟨A,hA,h₀,h₁⟩ := rates_bound q
  refine ⟨A,hA,fun l => (sides_ge h₀ h₁ hA).trans (add_le_add ?_ le_rfl)⟩
  rw [mul_left_comm _ 4]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [sides,sides,mul_sum]
  exact sum_le_sum fun p hp => rates_high hq (sides_even hp).1 (sides_even hp).2

end
end Linnik2.Blue

end

/- BlueTrace -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open KcDev.SingularWheel (twin twin_pos twin_le_one C2 C2_pos C2_tail_bound S Sq
  goldbachCoprimeCount goldbachCoprimeCount_eq_card goldbachCoprimeCount_prime
  goldbachCoprimeCount_prod_primes totient_prod_primes goldbachUnitSet mem_goldbachUnitSet)
variable {p z : ℕ} {U : Finset ℕ}

open Cubes.Full.Strong (stamp stamp_cycle stamp_natural)
open Cubes.Full.Strong.Origin (to_expect reduce_stamp raw_stamp)
open Cubes.Full.Half (wheelRaw)

lemma stamp_unit [NeZero w] (x : ℤ) :
    Strong.stamp w x = if IsUnit (x:ZMod w) then (w:ℝ)/w.totient else 0 := by
  have he := totient_euler w
  have hp : 0 < (w.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  rw [←(stamp_cycle w) (x:=((x:ZMod w).val:ℤ)) (y:=x) (by simp),
    stamp_natural (NeZero.pos _)]
  have hv : Shell.euler w.primeFactors = (w:ℝ)/w.totient :=
    (eq_div_iff hp.ne').mpr ((mul_comm ..).trans he)
  simp only [KcDev.SingularWheel.zmod_isUnit_iff_coprime_val, Nat.coprime_comm, hv]

lemma stamp_pair [NeZero w] (h : ℕ) :
    Ram.avg w (fun x => Strong.stamp w x * Strong.stamp w (x+h)) = Sq w h := by
  have h₁ (x : ZMod w) :
      Strong.stamp w ((-x).val:ℤ) * Strong.stamp w (((-x).val:ℤ)+h) =
      if IsUnit x ∧ IsUnit ((h:ZMod w)-x) then ((w:ℝ)/w.totient)^2 else 0 := by
    rw [stamp_unit,stamp_unit,Int.cast_add,Int.cast_natCast,Int.cast_natCast,
      ZMod.natCast_zmod_val,add_comm,←sub_eq_add_neg]
    by_cases hx : IsUnit x <;> by_cases hy : IsUnit ((h:ZMod w)-x) <;>
      simp [hx,hy,sq]
  rw [to_expect,← Fintype.expect_equiv (Equiv.neg (ZMod w)) (fun x =>
    Strong.stamp w ((-x).val:ℤ) * Strong.stamp w (((-x).val:ℤ)+h)) _ (fun _ => rfl)]
  simp_rw [h₁]
  have hg : univ.filter (fun x : ZMod w => IsUnit x ∧ IsUnit ((h:ZMod w)-x)) =
      goldbachUnitSet w h := by ext; simp [mem_goldbachUnitSet]
  rw [expect_eq_sum_div_card,←sum_filter,hg,sum_const,nsmul_eq_mul,card_univ,
    ZMod.card,Sq,goldbachCoprimeCount_eq_card]
  have hw : (w:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne w)
  have ht : (w.totient:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos w)).ne'
  field_simp

end
end Linnik2.Blue

end

/- BlueResidue -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open KcDev.SingularWheel (twin twin_pos twin_le_one C2 C2_pos C2_tail_bound S Sq
  goldbachCoprimeCount goldbachCoprimeCount_eq_card goldbachCoprimeCount_prime
  goldbachCoprimeCount_prod_primes totient_prod_primes goldbachUnitSet mem_goldbachUnitSet)
variable {p z : ℕ} {U : Finset ℕ}

open Cubes.Full.Strong (stamp stamp_cycle stamp_natural)
open Cubes.Full.Strong.Origin (to_expect reduce_stamp raw_stamp)
open Cubes.Full.Half (wheelRaw)

lemma stamp_ring (q : ℕ) :
    Strong.stamp (wheel q.factorial) = Strong.stamp (ringSize q) := by
  have hu : (ringSize q).primeFactors = (wheel q.factorial).primeFactors :=
    Nat.primeFactors_prod ground_pr
  funext x
  rw [Strong.stamp,Strong.stamp,hu]

theorem corr_wheel [NeZero X] (hw : wheel q.factorial ∣ X) :
    corr (wheelRaw q X) = rates q := by
  funext h
  let Q := ringSize q
  let : NeZero Q := ⟨(ring_pos q).ne'⟩
  let F := fun x : ℤ => Strong.stamp Q x * Strong.stamp Q (x+h)
  have hf : Ram.Cycle Q F := by
    intro x y hxy
    unfold F
    rw [stamp_cycle Q hxy,stamp_cycle Q (x:=x+h) (y:=y+h)
      (by rw [Int.cast_add,Int.cast_add,hxy])]
  have hg (x : ZMod X) :
      wheelRaw q X x * wheelRaw q X (x+h) = F x.val := by
    have h₀ := raw_stamp hw x.val
    rw [Int.cast_natCast,ZMod.natCast_zmod_val,stamp_ring] at h₀
    have h₁ := reduce_stamp hw x (h:ℤ)
    rw [Int.cast_natCast,stamp_ring] at h₁
    exact congrArg₂ (· * ·) h₀ h₁
  calc
    _ = Ram.avg X F := by rw [to_expect];exact expect_congr rfl (fun x _ => hg x)
    _ = Ram.avg Q F := Ram.avg_dvd (ring_pos _) hf ((ring_dvd q).trans hw)
    _ = _ := stamp_pair (w:=Q) h

lemma rate_score [NeZero X] (hw : wheel q.factorial ∣ X) :
    score l (corr (wheelRaw q X)) = score l (rates q) := by rw [corr_wheel hw]

end
end Linnik2.Blue

end

/- BlueExtend -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open KcDev.SingularWheel (twin twin_pos twin_le_one C2 C2_pos C2_tail_bound S Sq
  goldbachCoprimeCount goldbachCoprimeCount_eq_card goldbachCoprimeCount_prime
  goldbachCoprimeCount_prod_primes totient_prod_primes goldbachUnitSet mem_goldbachUnitSet)
variable {p z : ℕ} {U : Finset ℕ}

open Cubes.Full.Strong (stamp stamp_cycle stamp_natural)
open Cubes.Full.Strong.Origin (to_expect reduce_stamp raw_stamp)
open Cubes.Full.Half (wheelRaw)

def extendSlot (e : l ≤ m) (p : Slot l) : Slot m := (Fin.castLE e p.1, Fin.castLE e p.2)

lemma slot_inj (e : l ≤ m) : Function.Injective (extendSlot e) := by
  intro p u h
  simp only [extendSlot,Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext (congrArg (@Fin.val m) h.1)) (Fin.ext (congrArg (@Fin.val m) h.2))

abbrev Window (l : ℕ) := Slot l × Slot l
def block (F : ℕ → ℝ) (p : Window l) := off F (amount p.1) (amount p.2)
lemma block_sum (l : ℕ) (F : ℕ → ℝ) :
    (l:ℝ)^4*score l F = ∑ p : Window l, block F p := by
  rw [score_expand]
  exact (Fintype.sum_prod_type (fun p : Window l => block F p)).symm

lemma block_mono (e : l ≤ m) {U : Window l → ℝ} {V : Window m → ℝ}
    (hV : ∀ p, 0 ≤ V p)
    (hU : ∀ p, U p = V (extendSlot e p.1,extendSlot e p.2)) :
    ∑ p, U p ≤ ∑ p, V p := by
  let f := Prod.map (extendSlot e) (extendSlot e)
  have hi : Function.Injective f := by
    intro p q hp
    exact Prod.ext (slot_inj e (congrArg Prod.fst hp)) (slot_inj e (congrArg Prod.snd hp))
  refine le_trans (b:=∑ p ∈ univ.image f, V p) ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => hV p)
  rw [sum_image hi.injOn]
  exact (sum_congr rfl fun p _ => hU p).le

lemma score_mono (e : l ≤ m) {F : ℕ → ℝ} (hf : ∀ h, 0 ≤ F h) :
    (l:ℝ)^4*score l F ≤ (m:ℝ)^4*score m F := by
  rw [block_sum,block_sum]
  refine block_mono e ?_ (fun _ => rfl)
  intro p
  unfold block off
  split
  · exact hf _
  exact le_rfl

lemma score_diff (e : l ≤ m) {F : ℕ → ℝ} (hA : 0 ≤ A) (hf : ∀ h, F h ≤ A) :
    (m:ℝ)^4*score m F ≤ (l:ℝ)^4*score l F + ((m:ℝ)^4-(l:ℝ)^4)*A := by
  have hu (p : Window m) : 0 ≤ A-block F p := by
    unfold block off
    split
    · exact sub_nonneg.mpr (hf _)
    exact sub_nonneg.mpr hA
  have h := block_mono e (U:=fun p => A-block F p) hu (fun _ => rfl)
  have hc (t : ℕ) : (∑ _ : Window t, A) = (t:ℝ)^4*A := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    simp only [Window,Slot,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    ring
  rw [sum_sub_distrib,sum_sub_distrib,hc,hc] at h
  rw [block_sum,block_sum]
  linarith only [h]

end
end Linnik2.Blue

end

/- BlueScale -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open KcDev.SingularWheel (twin twin_pos twin_le_one C2 C2_pos C2_tail_bound S Sq
  goldbachCoprimeCount goldbachCoprimeCount_eq_card goldbachCoprimeCount_prime
  goldbachCoprimeCount_prod_primes totient_prod_primes goldbachUnitSet mem_goldbachUnitSet)
variable {p z : ℕ} {U : Finset ℕ}

open Cubes.Full.Strong (stamp stamp_cycle stamp_natural)
open Cubes.Full.Strong.Origin (to_expect reduce_stamp raw_stamp)
open Cubes.Full.Half (wheelRaw)
open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]

def minor (l : ℕ) := 4 * sides l S
def baseline : ℝ := C2/1296

lemma floor_scale : 0 < baseline := div_pos C2_pos (by norm_num)

lemma fourth_error (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ a+1) :
    b^4-a^4 ≤ 4*b^3 := by
  have hn : 0 ≤ b := ha.trans hab
  calc
    _ = (b-a)*(b+a)*(b^2+a^2) := by ring
    _ ≤ 1*(b+b)*(b^2+b^2) := by
      have he : b-a ≤ 1 := by linarith
      have : 0 ≤ b-a := sub_nonneg.mpr hab
      gcongr
    _ = _ := by ring

lemma floor_total (hl : 324 ≤ l) (hm : m ≤ l+1) :
    (m:ℝ)^4 * baseline ≤ minor l := by
  have h : (m:ℝ) ≤ 2*l := by exact_mod_cast (show m ≤ 2*l by omega)
  refine le_trans ?_ (S_mass hl)
  have hu := pow_le_pow_left₀ (Nat.cast_nonneg m) h 4
  unfold baseline
  linarith only [mul_le_mul_of_nonneg_right hu C2_pos.le]

theorem rate_edge (hq : 2 ≤ q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ l m : ℕ, l ≤ m → m ≤ l+1 →
    (m:ℝ)^4*score m (rates q) ≤ exp (4/(q:ℝ)) * minor l + 6*(m:ℝ)^3*A := by
  obtain ⟨A,hA,_,hf⟩ := rates_bound q
  obtain ⟨B,hB,hg⟩ := rate_mass hq
  refine ⟨A+B,add_nonneg hA hB,fun l m he hu => ?_⟩
  have h₁ : (l:ℝ) ≤ m := by exact_mod_cast he
  have h₂ : (m:ℝ) ≤ l+1 := by exact_mod_cast hu
  refine (score_diff he hA hf).trans ?_
  have h₃ := mul_le_mul_of_nonneg_right (fourth_error _ _ (Nat.cast_nonneg _) h₁ h₂) hA
  have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 3) hB
  unfold minor
  linarith only [h₃,h₄,hg l,mul_nonneg (by positivity : 0 ≤ (m:ℝ)^3) hA,
    mul_nonneg (by positivity : 0 ≤ (m:ℝ)^3) hB]

end
end Linnik2.Blue

end

/- BlueMargin -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open KcDev.SingularWheel (twin twin_pos twin_le_one C2 C2_pos C2_tail_bound S Sq
  goldbachCoprimeCount goldbachCoprimeCount_eq_card goldbachCoprimeCount_prime
  goldbachCoprimeCount_prod_primes totient_prod_primes goldbachUnitSet mem_goldbachUnitSet)
variable {p z : ℕ} {U : Finset ℕ}
open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]
open Cubes.Full.Half (Site advances by_ultra)
variable {t : ℝ}

lemma outer_margin (hc : C < 15/8) : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    (1+t)*(C*(1+t)+t) ≤ 15/8 := by
  have ht : Continuous (fun t : ℝ => (1+t)*(C*(1+t)+t)) := by fun_prop
  have ha := (ht.tendsto 0).eventually_lt_const (show (1+(0:ℝ))*(C*(1+0)+0) < 15/8 by simpa)
  obtain ⟨t,hp,he,hu⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
    ((ha.filter_mono nhdsWithin_le_nhds).and
      ((gt_mem_nhds (by norm_num : (0:ℝ) < 1) : ∀ᶠ t : ℝ in 𝓝 0, t < 1).filter_mono
      nhdsWithin_le_nhds))).exists
  exact ⟨t,hp,hu.le,he.le⟩

lemma exp_small (ht : 0 < t) :
    ∀ᶠ q : ℕ in atTop, exp (4/(q:ℝ)) ≤ 1+t := by
  have h := (tendsto_const_nhds (x:=(4:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  exact ((Real.continuous_exp.continuousAt.tendsto.comp h).eventually_lt_const
    (show exp 0 < 1+t by simpa)).mono fun _ e => e.le

omit [NeZero X] in
lemma span_close (hx : N < X) (hu : X ≤ N*2) :
    span 1 N ≤ span 1 X ∧ span 1 X ≤ span 1 N+1 := by
  have ht := Nat.log_mono_right (b:=2) hu
  rw [Nat.log_mul_base (by decide) (by omega)] at ht
  have h := Nat.log_mono_right (b:=2) hx.le
  rw [span_exact,span_exact,Nat.div_one,Nat.div_one]
  omega

lemma corr_positive (h : ℕ) : 0 ≤ corr (P X) h := by
  exact expect_nonneg fun _ _ => mul_nonneg (P_range _).1 (P_range _).1

end
end Linnik2.Blue

end

/- BlueRadius -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open KcDev.SingularWheel (twin twin_pos twin_le_one C2 C2_pos C2_tail_bound S Sq
  goldbachCoprimeCount goldbachCoprimeCount_eq_card goldbachCoprimeCount_prime
  goldbachCoprimeCount_prod_primes totient_prod_primes goldbachUnitSet mem_goldbachUnitSet)
variable {p z : ℕ} {U : Finset ℕ}
open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]
open Cubes.Full.Half (Site advances by_ultra)
variable {t : ℝ}

lemma debt_transfer (hx : N < X) (hl : 0 < l) (hle : l ≤ m)
    (hd : debt X ≤ ε*X)
    (h : score m (corr (P X)) ≤ C*score m (rates q) + ε) :
    4*sides l (actual N) ≤ (X:ℝ)*(C*((m:ℝ)^4*score m (rates q)) + 2*(m:ℝ)^4*ε) := by
  have h₀ := score_mono hle (corr_positive (X:=X))
  have h₁ := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (m:ℝ)^4)
  have h₂ := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg l)
    (Nat.cast_le (α:=ℝ) |>.mpr hle) 4) hd
    (show 0 ≤ debt X by unfold debt; positivity) (by positivity)
  refine (actual_bound hx hl).trans ?_
  linarith only [h₂,mul_le_mul_of_nonneg_left (h₀.trans h₁) (Nat.cast_nonneg X (α:=ℝ))]

lemma rate_transfer (hl : 324 ≤ l) (hm : m ≤ l+1)
    (hc : 0 ≤ C) (ht : 0 < t) (he : ε = t*baseline/3) (hq : exp (4/(q:ℝ)) ≤ 1+t)
    (hA : 6*C*A ≤ (m:ℝ)*ε)
    (hr : (m:ℝ)^4*score m (rates q) ≤ exp (4/(q:ℝ)) * minor l + 6*(m:ℝ)^3*A) :
    C*((m:ℝ)^4*score m (rates q)) + 2*(m:ℝ)^4*ε ≤ (C*(1+t)+t)*minor l := by
  have hs := floor_total hl hm
  have h₀ := floor_scale
  have hm' : 0 ≤ minor l := le_trans (by positivity) hs
  have h₁ := mul_le_mul_of_nonneg_left
    (hr.trans (add_le_add (mul_le_mul_of_nonneg_right hq hm') le_rfl)) hc
  have h₂ := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ (m:ℝ)^3)
  rw [he] at h₂ ⊢
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hs ht.le]

def verified (N : ℕ) :=
  sides (span 1 N) (actual N) ≤ (15/8 : ℝ)*N*sides (span 1 N) S

omit [NeZero X] in
lemma radius_transfer (hxt : (X:ℝ) ≤ (1+t)*N)
    (hl : 324 ≤ span 1 N) (ht : 0 < t)
    (hc : 0 ≤ C) (hu : (1+t)*(C*(1+t)+t) ≤ 15/8)
    (h : 4*sides (span 1 N) (actual N) ≤ (X:ℝ)*((C*(1+t)+t)*minor (span 1 N))) :
    verified N := by
  have hs := floor_total (m:=span 1 N) hl (Nat.le_succ _)
  have h₀ := floor_scale
  have hm' : 0 ≤ minor (span 1 N) := le_trans (by positivity) hs
  have h₁ := h.trans (mul_le_mul_of_nonneg_right hxt (by positivity))
  have h₂ := mul_le_mul_of_nonneg_right hu
    (mul_nonneg (Nat.cast_nonneg N (α:=ℝ)) hm')
  unfold minor at h₁ h₂
  unfold verified
  linarith only [h₁,h₂]

end
end Linnik2.Blue

end

/- BlueSite -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open KcDev.SingularWheel (twin twin_pos twin_le_one C2 C2_pos C2_tail_bound S Sq
  goldbachCoprimeCount goldbachCoprimeCount_eq_card goldbachCoprimeCount_prime
  goldbachCoprimeCount_prod_primes totient_prod_primes goldbachUnitSet mem_goldbachUnitSet)
variable {p z : ℕ} {U : Finset ℕ}
open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]
open Cubes.Full.Half (Site advances by_ultra)
variable {t : ℝ}
open Cubes.Full.Half (dilation)
variable {𝒰 : Ultrafilter Half.Site}

abbrev scale (x : Half.Site) := wheel x.n.factorial * x.N

lemma grows : Tendsto scale advances atTop := by
  intro S hS
  change ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    ∀ _ : NeZero N, ∀ _ : n.factorial ∣ N, wheel n.factorial * N ∈ S
  refine Eventually.of_forall fun n => ?_
  filter_upwards [(dilation (wheel_pos (Nat.factorial_pos n))).eventually
    (show ∀ᶠ X in atTop, X ∈ S from hS)] with _ h
  exact fun _ _ => h

def Cyclic (C : ℝ) := ∀ 𝒰 : Ultrafilter Half.Site, (𝒰 : Filter Half.Site) ≤ advances →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒰,
    score (span 1 (scale x)) (corr (P (scale x))) ≤
      C * score (span 1 (scale x)) (rates q) + ε

lemma margin_uniform (hc : 0 ≤ C) (hC : Cyclic C) (ht : 0 < t) (ht' : t ≤ 1)
    (hu : (1+t)*(C*(1+t)+t) ≤ 15/8) :
    ∀ᶠ x in advances, ∀ N : ℕ, N < scale x → (scale x:ℝ) ≤ (1+t)*N → verified N := by
  let ε := t*baseline/3
  have h₀ := floor_scale
  have he : 0 < ε := by unfold ε; positivity
  refine by_ultra fun 𝒰 h => ?_
  obtain ⟨q,hq,hs,ha⟩ :=
    ((eventually_ge_atTop 2).and ((exp_small ht).and (hC 𝒰 h ε he))).exists
  obtain ⟨A,_,hA⟩ := rate_edge hq
  have hX := grows.mono_left h
  have hm := (span_grows zero_lt_one).comp hX
  have hl := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hm
  filter_upwards [ha,hX.eventually (debt_small he),hm.eventually_ge_atTop 325,
    hl.eventually_ge_atTop (6*C*A/ε)] with x hx hd hl' hA'
  intro N hn hu'
  have hu'' : scale x ≤ N*2 := by
    have ht₂ : 1+t ≤ 2 := by linarith
    have h₁ := hu'.trans (mul_le_mul_of_nonneg_right ht₂ (Nat.cast_nonneg N))
    rw [mul_comm] at h₁
    exact_mod_cast h₁
  obtain ⟨h₁,h₂⟩ := span_close hn hu''
  change 325 ≤ span 1 (scale x) at hl'
  have h₃ : 324 ≤ span 1 N := by omega
  refine radius_transfer hu' h₃ ht hc hu ((debt_transfer hn (by omega) h₁ hd hx).trans ?_)
  exact mul_le_mul_of_nonneg_left (rate_transfer h₃ h₂ hc ht rfl hs
    ((div_le_iff₀ he).mp hA') (hA _ _ h₁ h₂)) (Nat.cast_nonneg _)

end
end Linnik2.Blue

end

/- BlueUnfold -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open KcDev.SingularWheel (twin twin_pos twin_le_one C2 C2_pos C2_tail_bound S Sq
  goldbachCoprimeCount goldbachCoprimeCount_eq_card goldbachCoprimeCount_prime
  goldbachCoprimeCount_prod_primes totient_prod_primes goldbachUnitSet mem_goldbachUnitSet)
variable {p z : ℕ} {U : Finset ℕ}
open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]
open Cubes.Full.Half (Site advances by_ultra)
variable {t : ℝ}
open Cubes.Full.Half (dilation)
variable {𝒰 : Ultrafilter Half.Site}

lemma choose_next (hw : 0 < w) (hd : 0 < d) (ht : 0 < t) (H : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ T : ℕ, H ≤ T ∧ 0 < T ∧ d ∣ T ∧ N < w*T ∧
    ((w*T:ℕ):ℝ) ≤ (1+t)*N := by
  have hg := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
    (((w*d:ℕ):ℝ)/t)
  filter_upwards [hg,eventually_ge_atTop (w*H)] with N h₁ h₂
  let T := d*(N/(w*d)+1)
  have hm : w*T = w*d*(N/(w*d)) + w*d := by unfold T;ring
  have hw' := Nat.mod_lt N (mul_pos hw hd)
  have he := Nat.mod_add_div N (w*d)
  have hn : N < w*T := by omega
  have hT : H ≤ T := le_of_lt ((Nat.mul_lt_mul_left hw).mp (h₂.trans_lt hn))
  refine ⟨T,hT,by unfold T; positivity,dvd_mul_right _ _,hn,?_⟩
  have hu : ((w*T:ℕ):ℝ) ≤ (N:ℝ)+(w*d:ℕ) := by
    exact_mod_cast (show w*T ≤ N+w*d by omega)
  have h₃ : ((w*d:ℕ):ℝ) ≤ N*t := (div_le_iff₀ ht).mp h₁
  linarith only [hu,h₃]

theorem cyclic_result (hc : 0 ≤ C) (hc' : C < 15/8) (hC : Cyclic C) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    sides (Nat.log 2 N / 20) (actual N) ≤ (15/8 : ℝ)*N*sides (Nat.log 2 N / 20) S := by
  obtain ⟨t,ht,ht',hu⟩ := outer_margin hc'
  have h := margin_uniform hc hC ht ht' hu
  change ∀ᶠ n : ℕ in atTop, ∀ᶠ T : ℕ in atTop,
    ∀ _ : NeZero T, ∀ _ : n.factorial ∣ T, ∀ N : ℕ, N < wheel n.factorial*T →
      ((wheel n.factorial*T:ℕ):ℝ) ≤ (1+t)*N → verified N at h
  obtain ⟨n,hn⟩ := h.exists
  obtain ⟨H,hH⟩ := eventually_atTop.1 hn
  have hg := choose_next (wheel_pos (Nat.factorial_pos n)) (Nat.factorial_pos n) ht H
  obtain ⟨N₀,hN⟩ := eventually_atTop.1 ((eventually_ge_atTop 4).and hg)
  refine ⟨N₀,(hN N₀ le_rfl).1,fun N h _ => ?_⟩
  obtain ⟨T,hT,hT',hd,h₁,h₂⟩ := (hN N h).2
  have he := hH T hT ⟨hT'.ne'⟩ hd N h₁ h₂
  rwa [verified,span_exact,Nat.div_one] at he

end
end Linnik2.Blue

end

/- BlueFlux -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]
open Cubes.Full.Half (ray primeRay)
variable {t : ℝ}

lemma avg_slots (f : I × J → ℝ) :
    (𝔼 p, f p) = 𝔼 i, 𝔼 j, f (i,j) := by
  rw [←univ_product_univ,expect_product]

def displace (f : ZMod X → ℝ) (a : ℕ) (x : ZMod X) := f (x-(a:ZMod X))

lemma corr_step (f : ZMod X → ℝ) (i j : ℕ) :
    corr f (change i j) = pair (displace f i) (displace f j) := by
  have h (a b : ℕ) (hb : b ≤ a) :
      corr f (change a b) = pair (displace f a) (displace f b) := by
    unfold pair corr displace
    rw [change,Nat.sub_eq_zero_of_le hb,add_zero,Nat.cast_sub hb]
    refine Fintype.expect_equiv (Equiv.addRight (a:ZMod X)) _ _ fun x => ?_
    simp [add_sub_assoc]
  rcases le_total i j with h₁|h₁
  · rw [pair_symm,←h _ _ h₁,show change i j = change j i by unfold change;omega]
  exact h _ _ h₁

lemma pair_means (F : I → ZMod X → ℝ) (G : J → ZMod X → ℝ) :
    (𝔼 i, 𝔼 j, pair (F i) (G j)) = pair (fun x => 𝔼 i, F i x) (fun x => 𝔼 j, G j x) := by
  simp only [pair,expect_mul]
  simp only [mul_expect]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun i _ => ?_
  rw [expect_comm]

def powerList (X l : ℕ) (i : Fin l) := -((2^(i.val+1):ℕ):ZMod X)
abbrev slide (l : ℕ) (f : ZMod X → ℝ) := shift (powerList X l) f
abbrev twice (l : ℕ) (f : ZMod X → ℝ) := slide l (slide l f)

omit [NeZero X] in
lemma twice_at (l : ℕ) (f : ZMod X → ℝ) (x : ZMod X) :
    twice l f x = 𝔼 p : Slot l, displace f (amount p) x := by
  rw [avg_slots]
  simp only [twice,slide,shift_at,powerList,displace,amount,Nat.cast_add,sub_eq_add_neg,
    neg_add,add_assoc]

omit [NeZero X] in
lemma slide_ray (f : ZMod X → ℝ) :
    slide (span 1 X) f = shift (-(ray X 1 1)) f := by
  have hg : powerList X (span 1 X) = -(ray X 1 1) := by
    funext i
    simp [ray,powerList]
  rw [slide,hg]

end
end Linnik2.Blue

end

/- BlueFull -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]
open Cubes.Full.Half (ray primeRay)
variable {t : ℝ}

def totalBlock (f : ZMod X → ℝ) (p : Window l) :=
  corr f (change (amount p.1) (amount p.2))

lemma total_sum (f : ZMod X → ℝ) (l : ℕ) :
    (l:ℝ)^4 * Model.size (twice l f) = ∑ p : Window l, totalBlock f p := by
  have he : (l:ℝ)^4 = (Fintype.card (Slot l):ℝ)*(Fintype.card (Slot l):ℝ) := by
    simp [Slot]
    ring
  have hm : Model.size (twice l f) = 𝔼 p : Slot l, 𝔼 u : Slot l, totalBlock f (p,u) := by
    simp only [totalBlock,corr_step]
    rw [pair_means]
    simp only [pair,Model.size,twice_at,sq]
  rw [hm,he,mul_assoc,Fintype.card_mul_expect,mul_sum,Fintype.sum_prod_type (fun p : Window l => totalBlock f p)]
  simp only [Fintype.card_mul_expect]

lemma missing (e : l ≤ m) (hf : ∀ x, 0 ≤ f x) :
    (m:ℝ)^4*score m (corr f) - (l:ℝ)^4*score l (corr f) ≤
    (m:ℝ)^4*Model.size (twice m f) - (l:ℝ)^4*Model.size (twice l f) := by
  have hu (p : Window m) : 0 ≤ totalBlock f p-block (corr f) p := by
    unfold totalBlock block off
    split
    · rw [sub_self]
    rw [sub_zero]
    exact expect_nonneg fun _ _ => mul_nonneg (hf _) (hf _)
  have h := block_mono e (U:=fun p => totalBlock f p - block (corr f) p) hu (fun _ => rfl)
  rw [sum_sub_distrib,sum_sub_distrib] at h
  rw [block_sum,block_sum,total_sum,total_sum]
  linarith only [h]

omit [NeZero X] in
lemma slide_add (l : ℕ) (f : ZMod X → ℝ) (x : ZMod X) :
    ((l+1:ℕ):ℝ)*slide (l+1) f x =
    (l:ℝ)*slide l f x + f (x-((2^(l+1):ℕ):ZMod X)) := by
  have he (m : ℕ) : (m:ℝ)*slide m f x = ∑ i : Fin m, f (x+powerList X m i) := by
    simpa only [Fintype.card_fin,slide,shift_at] using Fintype.card_mul_expect
      (fun i : Fin m => f (x+powerList X m i))
  rw [he,he,Fin.sum_univ_castSucc]
  simp [powerList,sub_eq_add_neg]

omit [NeZero X] in
lemma slide_displace (l a : ℕ) (f : ZMod X → ℝ) (x : ZMod X) :
    slide l (displace f a) x = slide l f (x-a) := by
  refine expect_congr rfl fun i _ => ?_
  exact congrArg f (by rw [sub_add_eq_add_sub])

end
end Linnik2.Blue

end

/- BlueDrop -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]
open Cubes.Full.Half (ray primeRay)
variable {t : ℝ}

omit [NeZero X] in
lemma slide_nn (hf : ∀ x, 0 ≤ f x) (m : ℕ) (x : ZMod X) : 0 ≤ slide m f x :=
  expect_nonneg fun _ _ => hf _

omit [NeZero X] in
lemma upper_change (h : m = l+1) (hf : ∀ x, 0 ≤ f x) (x : ZMod X) :
    (m:ℝ)^2*twice m f x - (l:ℝ)^2*twice l f x ≤
      2*m*slide m f (x-((2^m:ℕ):ZMod X)) := by
  subst m
  have e₁ := slide_add l (slide (l+1) f) x
  have e₂ := slide_add l (slide l f) x
  have e₃ := slide_add l f (x-((2^(l+1):ℕ):ZMod X))
  have h₁ : slide l (slide (l+1) f) x = slide (l+1) (slide l f) x :=
    congrFun (shift_cross ..) x
  rw [h₁] at e₁
  unfold twice
  linarith only [congrArg (fun u => ((l+1:ℕ):ℝ) * u) e₁,
    congrArg (fun u => (l:ℝ)*u) e₂,e₃,hf (x-((2^(l+1):ℕ):ZMod X)-((2^(l+1):ℕ):ZMod X))]

lemma square_diff {a b v n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : 0 ≤ n) (hv : 0 ≤ v)
    (he : n^2*a-b ≤ 2*n*v) :
    (n^2*a)^2-b^2 ≤ 2*n^3*(a^2+v^2) := by
  by_cases h : n^2*a ≤ b
  · exact (sub_nonpos.mpr (pow_le_pow_left₀ (by positivity) h 2)).trans (by positivity)
  have hd : 0 ≤ n^2*a-b := sub_nonneg.mpr (le_of_not_ge h)
  have e := mul_le_mul he (show n^2*a+b ≤ 2*n^2*a by linarith) (by positivity) (by positivity)
  linarith only [e,mul_nonneg (pow_nonneg hn 3) (sq_nonneg (a-v))]

omit [NeZero X] in
lemma square_drop (h : m = l+1) (hf : ∀ x, 0 ≤ f x) (x : ZMod X) :
    (m:ℝ)^4*(twice m f x)^2 - (l:ℝ)^4*(twice l f x)^2 ≤
      2*m^3*((twice m f x)^2+(slide m f (x-((2^m:ℕ):ZMod X)))^2) := by
  have e := square_diff (slide_nn (slide_nn hf m) m x)
    (mul_nonneg (sq_nonneg _) (slide_nn (slide_nn hf l) l x))
    (Nat.cast_nonneg m) (slide_nn hf m _) (upper_change h hf x)
  linarith only [e]

lemma trim_score (hl : l ≤ m) (hm : m ≤ l+1) (hf : ∀ x, 0 ≤ f x) :
    (m:ℝ)^4*score m (corr f) - (l:ℝ)^4*score l (corr f) ≤
      4*m^3*Model.size (slide m f) := by
  rcases hl.eq_or_lt with rfl|h
  · rw [sub_self]
    exact mul_nonneg (by positivity) (size_nn _)
  have he : m = l+1 := by omega
  let : NeZero m := ⟨by omega⟩
  have hu : (𝔼 x, (slide m f (x-((2^m:ℕ):ZMod X)))^2) = Model.size (slide m f) := by
    simp only [sub_eq_add_neg]
    exact mean_shift _ (fun x => (slide m f x)^2)
  have hb := expect_le_expect (s:=univ) fun x _ => square_drop he hf x
  rw [expect_sub_distrib,←mul_expect,←mul_expect,←mul_expect,expect_add_distrib,hu] at hb
  have hs : Model.size (twice m f) ≤ Model.size (slide m f) := shift_short _ _
  refine (missing hl hf).trans ?_
  unfold Model.size at hb hs ⊢
  linarith only [hb,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (m:ℝ)^3)]

end
end Linnik2.Blue

end

/- BlueLimit -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open KcDev.SingularWheel (twin twin_pos twin_le_one C2 C2_pos C2_tail_bound S Sq
  goldbachCoprimeCount goldbachCoprimeCount_eq_card goldbachCoprimeCount_prime
  goldbachCoprimeCount_prod_primes totient_prod_primes goldbachUnitSet mem_goldbachUnitSet)
variable {p z : ℕ} {U : Finset ℕ}
open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]
open Cubes.Full.Half (Site advances by_ultra)
variable {t : ℝ}
open Cubes.Full.Half (dilation)
variable {𝒰 : Ultrafilter Half.Site}

open Cubes.Full.Half (wheelRaw prime_marginal)
lemma slide_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x in advances,
    Model.size (slide (span 1 (scale x)) (P (scale x))) ≤ A := by
  obtain ⟨A,hA,h⟩ := prime_marginal zero_lt_one zero_lt_one (by decide : 2 ≤ 8)
  refine ⟨A,hA,?_⟩
  change ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    ∀ _ : NeZero N, ∀ _ : n.factorial ∣ N,
    Model.size (slide (span 1 (wheel n.factorial*N)) (P (wheel n.factorial*N))) ≤ A
  refine Eventually.of_forall fun n => ?_
  filter_upwards [h n] with N hN
  intro hz _
  rw [slide_ray]
  exact hN

lemma late_wheel (q : ℕ) : ∀ᶠ x in advances, wheel q.factorial ∣ scale x := by
  change ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ _ : NeZero N, ∀ _ : n.factorial ∣ N,
    wheel q.factorial ∣ wheel n.factorial * N
  filter_upwards [eventually_ge_atTop q] with n hn
  exact Eventually.of_forall fun _ _ _ => (Half.wheel_chain hn).trans (dvd_mul_right _ _)

def evenCount (X : ℕ) := span 2 X * 2

lemma trim_transfer (hc : 0 ≤ C) (he : 0 < ε) (hm : 0 < span 1 X)
    (hd : 8*Model.size (slide (span 1 X) (P X)) ≤ (span 1 X:ℝ)*ε)
    (h : score (evenCount X) (corr (P X)) ≤ C*score (evenCount X) (rates q) + ε/2) :
    score (span 1 X) (corr (P X)) ≤ C*score (span 1 X) (rates q) + ε := by
  have hl : evenCount X ≤ span 1 X ∧ span 1 X ≤ evenCount X + 1 := by
    simp only [evenCount,span_exact,Nat.div_one]
    omega
  obtain ⟨_,_,h₀,_⟩ := rates_bound q
  have h₁ := trim_score hl.1 hl.2 (fun x : ZMod X => (P_range x).1)
  have h₂ := mul_le_mul_of_nonneg_left (score_mono hl.1 h₀) hc
  have h₃ := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (span 1 X:ℝ)^3)
  have h₄ := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (evenCount X:ℝ)^4)
  have h₅ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le (α:=ℝ) |>.mpr hl.1) 4) he.le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (span 1 X:ℝ)^4)
  linarith only [h₁,h₂,h₃,h₄,h₅]

end
end Linnik2.Blue

end

/- BlueEven -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open KcDev.SingularWheel (twin twin_pos twin_le_one C2 C2_pos C2_tail_bound S Sq
  goldbachCoprimeCount goldbachCoprimeCount_eq_card goldbachCoprimeCount_prime
  goldbachCoprimeCount_prod_primes totient_prod_primes goldbachUnitSet mem_goldbachUnitSet)
variable {p z : ℕ} {U : Finset ℕ}
open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]
open Cubes.Full.Half (Site advances by_ultra)
variable {t : ℝ}
open Cubes.Full.Half (dilation)
variable {𝒰 : Ultrafilter Half.Site}

open Cubes.Full.Half (wheelRaw)

def Aligned (C : ℝ) := ∀ 𝒰 : Ultrafilter Half.Site, (𝒰 : Filter Half.Site) ≤ advances →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒰,
    score (evenCount (scale x)) (corr (P (scale x))) ≤
      C * score (evenCount (scale x)) (corr (wheelRaw q (scale x))) + ε

theorem Aligned.cyclic (h : Aligned C) (hc : 0 ≤ C) : Cyclic C := by
  obtain ⟨A,_,hA⟩ := slide_bound
  intro 𝒰 hu ε he
  have ht := (span_grows zero_lt_one).comp grows
  have hl := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ht
  filter_upwards [h 𝒰 hu _ (half_pos he)] with q hq
  filter_upwards [hq,((late_wheel q).filter_mono hu),hA.filter_mono hu,
    (ht.eventually_ge_atTop 1).filter_mono hu,
    (hl.eventually_ge_atTop (8*A/ε)).filter_mono hu] with x hx hw h₀ hm hs
  rw [corr_wheel hw] at hx
  have hd := (div_le_iff₀ he).mp hs
  exact trim_transfer hc he hm
    ((mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 8)).trans hd) hx

end
end Linnik2.Blue

end

/- BlueZip -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]
open Cubes.Full.Half (ray primeRay)
variable {t : ℝ}
variable {p u : Slot d} {r s : Slot m}

def weave (m d : ℕ) : Slot m × Slot d ≃ Slot (m*d) :=
  (Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)

lemma slot_split (F : Slot (m*d) → ℝ) :
    (𝔼 p, F p) = 𝔼 p : Slot d, 𝔼 r : Slot m, F (weave m d (r,p)) := by
  rw [expect_comm,←avg_slots (fun z => F (weave m d z))]
  exact (Fintype.expect_equiv (weave m d) _ _ (fun _ => rfl)).symm

lemma woven_score (m d : ℕ) (F : ℕ → ℝ) :
    score (m*d) F = 𝔼 p : Slot d, 𝔼 u : Slot d, 𝔼 r : Slot m, 𝔼 s : Slot m,
      off F (amount (weave m d (r,p))) (amount (weave m d (s,u))) := by
  rw [score,slot_split]
  refine expect_congr rfl fun p _ => ?_
  conv_rhs => rw [expect_comm]
  exact expect_congr rfl fun r _ => slot_split _

lemma fromThree_iff (i j : ℕ) : fromThree i j ↔ i % 3 ≠ j % 3 := by
  unfold fromThree change
  omega

lemma woven_step (hd : Even d) (p : Fin d) (r : Fin m) :
    2^((finProdFinEquiv (r,p)).val+1) ≡ 2^(p.val+1) [MOD 3] := by
  obtain ⟨k,hk⟩ := hd
  change 2^(p.val+d*r.val+1) ≡ 2^(p.val+1) [MOD 3]
  rw [show p.val+d*r.val+1 = (p.val+1)+2*(k*r.val) by subst d;ring,pow_add,pow_mul]
  have h : (2:ℕ)^2 ≡ 1 [MOD 3] := by decide
  simpa only [one_pow,mul_one] using (h.pow (k*r.val)).mul_left (2^(p.val+1))

lemma woven_value (hd : Even d) (p : Slot d) (r : Slot m) :
    amount (weave m d (r,p)) % 3 = amount p % 3 :=
  (woven_step hd p.1 r.1).add (woven_step hd p.2 r.2)

lemma woven_from (hd : Even d) (p u : Slot d) (r s : Slot m) :
    fromThree (amount (weave m d (r,p))) (amount (weave m d (s,u))) ↔
      fromThree (amount p) (amount u) := by
  rw [fromThree_iff,fromThree_iff,woven_value hd,woven_value hd]

end
end Linnik2.Blue

end

/- BlueLanes -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half (P P_range)
variable [NeZero X]
open Cubes.Full.Half (ray primeRay)
variable {t : ℝ}
variable {p u : Slot d} {r s : Slot m}

abbrev pulse (i : Fin d) (f : ZMod X → ℝ) := shift (-(ray X d (1*2^i.val))) f
abbrev echoTwo (f : ZMod X → ℝ) (p : Slot d) := pulse p.1 (pulse p.2 f)
def cost (Y : Slot d → ZMod X → ℝ) :=
  𝔼 p : Slot d, 𝔼 u : Slot d, if fromThree (amount p) (amount u) then pair (Y p) (Y u) else 0
def runCost (d : ℕ) (f : ZMod X → ℝ) := cost (echoTwo f (d:=d))

lemma cost_eq (Y : Slot d → ZMod X → ℝ) :
    cost Y = 𝔼 v : Window d, if fromThree (amount v.1) (amount v.2)
      then pair (Y v.1) (Y v.2) else 0 := by rw [avg_slots];rfl

omit [NeZero X] in
lemma echo_at (f : ZMod X → ℝ) (p : Slot d) (x : ZMod X) :
    echoTwo f p x = 𝔼 r : Slot (span d X), displace f (amount (weave _ d (r,p))) x := by
  rw [avg_slots]
  simp only [echoTwo,pulse,shift_at,Pi.neg_apply]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => congrArg f ?_
  change x + -ray X d (1*2^p.1.val) i + -ray X d (1*2^p.2.val) j =
    x - ((2^(p.1.val+d*i.val+1)+2^(p.2.val+d*j.val+1):ℕ):ZMod X)
  rw [add_assoc,←neg_add,Nat.cast_add,ray,ray,one_mul,one_mul, add_assoc p.1.val,add_assoc p.2.val,pow_add 2 p.1.val,pow_add 2 p.2.val]
  rw [sub_eq_add_neg]

lemma echo_pair (f : ZMod X → ℝ) (p u : Slot d) :
    (𝔼 r : Slot (span d X), 𝔼 s : Slot (span d X),
      corr f (change (amount (weave _ d (r,p))) (amount (weave _ d (s,u))))) =
    pair (echoTwo f p) (echoTwo f u) := by
  simp only [corr_step]
  rw [pair_means]
  simp only [pair,echo_at]

theorem woven_cost (hd : Even d) (f : ZMod X → ℝ) :
    score (span d X * d) (corr f) = runCost d f := by
  rw [woven_score,runCost,cost]
  refine expect_congr rfl fun p _ => expect_congr rfl fun u _ => ?_
  by_cases h : fromThree (amount p) (amount u)
  · simp only [off,woven_from hd,h,↓reduceIte]
    exact echo_pair f p u
  simp [off,woven_from hd,h]

end
end Linnik2.Blue

end

/- BlueDouble -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

lemma backward_fourth (hm : HasMoment o Y 4) (hd : 0 < d) (h : ℕ) :
    HasMoment o (backShift d h Y) 4 := by
  obtain ⟨D,hD,ha⟩ := hm
  refine ⟨D,hD,?_⟩
  filter_upwards [ha,o.span hd] with x hx hs
  let : NeZero (span d x.modulus) := ⟨hs.ne'⟩
  exact (fourth_drop _ _).trans hx

lemma twice_test (hp : Profile o d h Y) (hd : 0 < d) (hh : 0 < h) (hj : 0 < j)
    (hz : HasMoment o Z 4) :
    Fades o (fun x => pair (backShift d j (rawPrime d h neutral) x-backShift d j Y x)
        (backShift d j Z x)) := by
  have h₁ := hp.test hd hh hd hj (forward_shape hd (backward_fourth hz hd j) j)
  refine h₁.change fun x => ?_
  unfold forward backShift
  rw [pair_adj,←map_sub,pair_symm]

lemma twice_near (hp : Profile o d h Y) (hd : 0 < d) (hh : 0 < h) (hj : 0 < j)
    (he : 0 < ε) :
    ∀ᶠ x in o.models, Model.size (backShift d j (rawPrime d h neutral) x -
      backShift d j Y x) ≤ ε := by
  have hm := o.raw_moment hd hh (by decide : 4 ≤ 8)
  have hn := hp.moment (by decide : 4 ≤ 8)
  filter_upwards [twice_test hp hd hh hj hm _ (half_pos he),
    twice_test hp hd hh hj hn _ (half_pos he)] with x hx hy
  rw [←pair_self,pair_sub,pair_symm _ (_-_)]
  rw [pair_symm (backShift d j Y x) (_-_)]
  linarith only [(abs_le.mp hx).2,(abs_le.mp hy).1]

end
end Linnik2.Blue

end

/- BlueNear -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

lemma double_near (hL : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hd : 0 < d) (hs : d ≤ s)
    (p : Slot d) (he : 0 < ε) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      Model.size (echoTwo (P x.modulus) p - echoTwo (fixedPrime L₁ j q x) p) ≤ ε := by
  have ha : 0 < 1*2^p.1.val := by positivity
  have hb : 0 < 1*2^p.2.val := by positivity
  have he' : 0 < ε/4 := by positivity
  obtain ⟨Y,hY⟩ := o.profile hd hb hs
  filter_upwards [hL.flat hv hY hd hb he'] with j hj
  filter_upwards [hj] with q hq
  filter_upwards [hq,(twice_near hY hd hb ha he').filter_mono hv,
    (o.span hd).filter_mono hv] with x hx hy hm
  let : NeZero (span d x.modulus) := ⟨hm.ne'⟩
  rw [fixed_shift] at hx
  simp only [backShift,rawPrime,primeRay,color_trivial,mul_one] at hy
  have hz := (shift_short (-(ray x.modulus d (1*2^p.1.val))) _).trans hx
  rw [map_sub] at hz
  unfold echoTwo pulse
  rw [←sub_add_sub_cancel _ (shift (-(ray x.modulus d (1*2^p.1.val))) (Y x)) _]
  exact (size_split ..).trans ((add_le_add (mul_le_mul_of_nonneg_left hy zero_le_two)
    (mul_le_mul_of_nonneg_left hz zero_le_two)).trans_eq (by ring))

lemma double_size (o : Run s (k+1) neutral η) (hd : 0 < d) (p : Slot d) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x in o.models, Model.size (echoTwo (P x.modulus) p) ≤ A := by
  obtain ⟨A,hA,h⟩ := o.raw_moment hd (show 0 < 1*2^p.2.val by positivity) (by decide : 2 ≤ 8)
  refine ⟨A,hA,?_⟩
  filter_upwards [h,o.span hd] with x hx hm
  let : NeZero (span d x.modulus) := ⟨hm.ne'⟩
  simp only [rawPrime,primeRay,color_trivial,mul_one] at hx
  exact (shift_short _ _).trans hx

end
end Linnik2.Blue

end

/- BlueFixed -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

lemma pair_price [NeZero X] (hf : Model.size f ≤ A) (hg : Model.size g ≤ D)
    (he : 0 < ε)
    (hx : Model.size (f-F) ≤ min 1 (ε^2 / D)) (hy : Model.size (g-G) ≤ ε^2/(2*A+2))
    (hb : 0 < D) : |pair f g - pair F G| ≤ 2*ε := by
  have hA := (size_nn _).trans hf
  have hu : Model.size F ≤ 2*A+2 := by
    have h := (size_minus f (f-F)).trans (add_le_add
      (mul_le_mul_of_nonneg_left hf zero_le_two)
      (mul_le_mul_of_nonneg_left (le_min_iff.mp hx).1 zero_le_two))
    rwa [sub_sub_cancel,mul_one] at h
  have h₁ := pair_abs_bound (le_min_iff.mp hx).2 hg
  have h₂ := pair_abs_bound hy hu
  rw [div_mul_cancel₀ _ hb.ne',sqrt_sq he.le,pair_sub] at h₁
  rw [div_mul_cancel₀ _ (by positivity),sqrt_sq he.le,pair_sub,pair_symm g F,pair_symm G F] at h₂
  exact (abs_sub_le _ (pair F g) _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

lemma double_pair (hL : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hd : 0 < d) (hs : d ≤ s)
    (v : Window d) (he : 0 < ε) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      |pair (echoTwo (Half.P x.modulus) v.1) (echoTwo (Half.P x.modulus) v.2) -
       pair (echoTwo (fixedPrime L₁ j q x) v.1) (echoTwo (fixedPrime L₁ j q x) v.2)| ≤ ε := by
  obtain ⟨A,hA,h₁⟩ := double_size o hd v.1
  obtain ⟨B,hB,h₂⟩ := double_size o hd v.2
  filter_upwards [double_near hL hv hd hs v.1 (show 0 < min 1 ((ε/2)^2/B) by positivity),
    double_near hL hv hd hs v.2 (show 0 < (ε/2)^2/(2*A+2) by positivity)] with j hj hj'
  filter_upwards [hj,hj'] with q hq hq'
  filter_upwards [hq,hq',h₁.filter_mono hv,h₂.filter_mono hv] with x hx hy ha hb
  exact (pair_price ha hb (half_pos he) hx hy hB).trans_eq (by ring)

theorem transfer_actual (hL : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hd : 0 < d) (hs : d ≤ s) (he : 0 < ε) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      |runCost d (Half.P x.modulus) - runCost d (fixedPrime L₁ j q x)| ≤ ε := by
  let : NeZero d := ⟨hd.ne'⟩
  filter_upwards [eventually_all.mpr fun v => double_pair hL hv hd hs v he] with j hj
  filter_upwards [eventually_all.mpr hj] with q hq
  filter_upwards [eventually_all.mpr hq] with x hx
  rw [runCost,runCost,cost_eq,cost_eq,←expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun v _ => ?_)
  split
  · exact hx v
  rw [sub_self,abs_zero]
  exact he.le

end
end Linnik2.Blue

end

/- BlueModel -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

def ModelStep (C : ℝ) (k : ℕ) :=
  ∀ {ι : Type} {ℱ : Filter ι} [NeBot ℱ] {L₁ : ι → FieldAt}
    {𝒱 : Ultrafilter Sample} {o : Run 2 (k+1) neutral 0.5},
    ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁ → (𝒱 : Filter Sample) ≤ o.models →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      runCost 2 (fixedPrime L₁ j q x) ≤ C * runCost 2 (fixedWeight q x) + ε

lemma return_site {P₁ : Half.Site → Prop} (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hh : ∀ᶠ x : Sample in 𝒱, P₁ x.site) : ∀ᶠ x in o.U, P₁ x := by
  by_contra h
  have hn := (on_run o (Ultrafilter.eventually_not.mpr h)).filter_mono hv
  obtain ⟨_,hp,hn'⟩ := (hh.and hn).exists
  exact hn' hp

theorem ModelStep.aligned (h : ModelStep C k) (hk : 16384 < k+1)
    (h₂ : 2*exponent (Vertex (Bool × Unit)) < k+1) : Aligned C := by
  intro 𝒰 hu ε he
  let o : Run 2 (k+1) neutral 0.5 := ⟨𝒰,hu,one_dvd _,hk,by norm_num,by norm_num⟩
  obtain ⟨𝒱,hv⟩ := o.atLevel_filter
  have hr : RefinesAll o 𝒱 := hv
  have hw : (𝒱 : Filter Sample) ≤ o.models := hv 2
  obtain ⟨M,ℱ,hℱ,ha,hM⟩ := hr.represent h₂
  have hL := hM entire
  rw [ha] at hL
  obtain ⟨j,hj,hj'⟩ := ((h hL hw _ (half_pos he)).and
    (transfer_actual hL hw (by decide : 0 < 2) le_rfl (half_pos he))).exists
  filter_upwards [hj,hj'] with q hq hq'
  refine return_site hw ?_
  filter_upwards [hq,hq'] with x hx hy
  rw [evenCount,woven_cost (by decide : Even 2),woven_cost (by decide : Even 2)]
  change runCost 2 (Half.P x.modulus) ≤ C * runCost 2 (fixedWeight q x) + ε
  linarith only [hx,(abs_le.mp hy).2]

end
end Linnik2.Blue

end

/- BlueFringe -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

lemma score_abs [NeZero l] {F : ℕ → ℝ} (hF : ∀ h, |F h| ≤ A) : |score l F| ≤ A := by
  have hA := (abs_nonneg _).trans (hF 0)
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun p _ =>
    (abs_expect_le _ _).trans (expect_le univ_nonempty fun u _ => ?_))
  unfold off
  split
  · exact hF _
  rw [abs_zero]
  exact hA

lemma score_fringe [NeZero l] (hl : l ≤ m) (hd : m ≤ l+d) {F : ℕ → ℝ}
    (hF : ∀ h, |F h| ≤ A) :
    (m:ℝ)^4 * (score m F - score l F) ≤ 8*(m:ℝ)^3*d*A := by
  have he := (abs_nonneg _).trans (hF 0)
  have hx : (l:ℝ) ≤ m := by exact_mod_cast hl
  have hh : (m:ℝ)-l ≤ d := by rw [sub_le_iff_le_add'];exact_mod_cast hd
  have hp : 0 ≤ (m:ℝ)-l := sub_nonneg.mpr hx
  have hn : (m:ℝ)^4-(l:ℝ)^4 ≤ 4*(m:ℝ)^3*d := by
    calc
      _ = ((m:ℝ)-l)*(m+l)*(m^2+l^2) := by ring
      _ ≤ (d:ℝ)*(m+m)*(m^2+m^2) := by gcongr
      _ = _ := by ring
  have ht : 0 ≤ (m:ℝ)^4-(l:ℝ)^4 := sub_nonneg.mpr
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hx _)
  have h₁ := score_diff hl he (fun h => (abs_le.mp (hF h)).2)
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (score_abs hF (l:=l))).1 ht
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hn he]

lemma score_neg (l : ℕ) (F : ℕ → ℝ) : score l (-F) = -score l F := by
  simp only [score,←expect_neg_distrib]
  refine expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => ?_
  unfold off
  split <;> simp

lemma score_alter [NeZero l] (hl : l ≤ m) (hd : m ≤ l+d) {F : ℕ → ℝ}
    (hF : ∀ h, |F h| ≤ A) (hx : 8*(d:ℝ)*A ≤ (m:ℝ)*ε) :
    |score m F - score l F| ≤ ε := by
  have hm := lt_of_lt_of_le (NeZero.pos l) hl
  have ht (G : ℕ → ℝ) (hG : ∀ h, |G h| ≤ A) : score m G - score l G ≤ ε := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ)^4)
    exact (score_fringe hl hd hG).trans (by
      linarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (m:ℝ)^3)])
  have h' := ht (-F) (fun h => by simpa using hF h)
  rw [score_neg,score_neg] at h'
  exact abs_le.mpr ⟨by linarith only [h'],ht _ hF⟩

end
end Linnik2.Blue

end

/- BlueStride -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

lemma corr_abs [NeZero X] (hf : ∀ y, |f y| ≤ A) (i : ℕ) : |corr f i| ≤ A^2 := by
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun y _ => ?_)
  rw [abs_mul,sq]
  exact mul_le_mul (hf _) (hf _) (abs_nonneg _) ((abs_nonneg _).trans (hf y))

lemma near_stride (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hz : ∀ᶠ x in 𝒱, ∀ y, |Z x y| ≤ A) (hd : 0 < d) (hb : Even d) (he : 0 < ε) :
    ∀ᶠ x in 𝒱, |score (span 1 x.modulus) (corr (Z x)) - runCost d (Z x)| ≤ ε := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp
    ((span_grows zero_lt_one).comp o.space_tends)
  filter_upwards [hz,(o.span hd).filter_mono hv,
    (ht.eventually_ge_atTop (8*(d:ℝ)*A^2/ε)).filter_mono hv] with x hx hm hu
  let : NeZero (span d x.modulus * d) := ⟨(mul_pos hm hd).ne'⟩
  obtain ⟨h₁,h₂⟩ := span_compare hd x.modulus
  rw [←woven_cost hb]
  exact score_alter h₁ (show span 1 x.modulus ≤ span d x.modulus*d+d by omega)
    (corr_abs hx) ((div_le_iff₀ he).mp hu)

lemma stride_cost (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hz : ∀ᶠ x in 𝒱, ∀ y, |Z x y| ≤ A) (hd : 0 < d) (hb : Even d) (he : 0 < ε) :
    ∀ᶠ x in 𝒱, |runCost 2 (Z x)-runCost d (Z x)| ≤ ε := by
  filter_upwards [near_stride hv hz (by decide : 0 < 2) (by decide) (half_pos he),
    near_stride hv hz hd hb (half_pos he)] with x h₁ h₂
  rw [abs_sub_comm] at h₁
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (add_halves _))

lemma fixed_bound (q : ℕ) (x : Sample) (y : x.Space) :
    |fixedWeight q x y| ≤ residueMass q.factorial :=
  cube.mp (raw_cap q x.modulus) y

lemma approx_bound {idx : ι} (h : FromTrain 𝒱 s (k+1) (L₁ idx)) (q : ℕ) :
    ∃ A : ℝ, ∀ᶠ x in 𝒱, ∀ y, |fixedPrime L₁ idx q x y| ≤ A := by
  obtain ⟨D,_,hD⟩ := h.cube
  refine ⟨residueMass q.factorial * (D+1),?_⟩
  filter_upwards [hD] with x hx
  intro y
  simp only [fixedPrime,fields,Pi.add_apply,Pi.mul_apply,Pi.one_apply,abs_mul]
  exact mul_le_mul (fixed_bound q x y)
    ((abs_add_le _ _).trans (add_le_add (hx y) abs_one.le))
    (abs_nonneg _) (zero_le_one.trans (residue_ge _))

end
end Linnik2.Blue

end

/- BlueExact -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

def ExactStep (C : ℝ) (k : ℕ) :=
  ∀ {ι : Type} {ℱ : Filter ι} [NeBot ℱ] {L₁ : ι → FieldAt}
    {𝒱 : Ultrafilter Sample} {o : Run 2 (k+1) neutral 0.5},
    ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁ → (𝒱 : Filter Sample) ≤ o.models →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      runCost q.factorial (fixedPrime L₁ j q x) ≤
        C * runCost q.factorial (fixedWeight q x) + ε

theorem ExactStep.lift (hh : ExactStep C k) (hc : 0 ≤ C) : ModelStep C k := by
  intro ι ℱ _ L₁ 𝒱 o hL hv ε he
  let δ := ε/(2+C)
  have hn : 0 < 2+C := by positivity
  have hδ := div_pos he hn
  filter_upwards [hh hL hv _ hδ,(hL.tends 2).eventually (Half.trained ..)] with j hj h
  filter_upwards [hj,eventually_ge_atTop 2] with q hq hu
  obtain ⟨A,hA⟩ := approx_bound h q
  have hd : Even q.factorial := even_iff_two_dvd.mpr (Nat.dvd_factorial (by decide) hu)
  have hw : ∀ᶠ x in 𝒱, ∀ y, |fixedWeight q x y| ≤ residueMass q.factorial :=
    Eventually.of_forall fun x => fixed_bound _ x
  filter_upwards [hq,stride_cost hv (Z:=fixedPrime L₁ j q) hA (Nat.factorial_pos _) hd hδ,
    stride_cost hv (Z:=fixedWeight q) hw (Nat.factorial_pos _) hd hδ] with x hx h₁ h₂
  linarith only [hx,(abs_le.mp h₁).2,mul_le_mul_of_nonneg_left (abs_le.mp h₂).1 hc,
    mul_div_cancel₀ ε hn.ne']

theorem ExactStep.done (hh : ExactStep C k) (hc : 0 ≤ C) (hC : C < 15/8)
    (hk : 16384 < k+1) (h₂ : 2*exponent (Vertex (Bool × Unit)) < k+1) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    sides (Nat.log 2 N / 20) (actual N) ≤
      (15/8 : ℝ)*N*sides (Nat.log 2 N / 20) KcDev.SingularWheel.S :=
  cyclic_result hc hC (Aligned.cyclic (ModelStep.aligned (hh.lift hc) hk h₂) hc)

end
end Linnik2.Blue

end

/- BlueDrift -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

abbrev counter (i : Fin d) (f : ZMod X → ℝ) := shift (ray X d (1*2^i.val)) f

def drift (d : ℕ) (W : ZMod X → ℝ) (x : ZMod X) :=
  𝔼 p : Slot d, 𝔼 u : Slot d, if fromThree (amount p) (amount u) then
    counter p.2 (counter p.1 (echoTwo W u)) x else 0

lemma inv_shift (a : I → ZMod X) (hw : Invariant w W) : Invariant w (shift a W) := by
  intro x y
  simp only [shift_at]
  exact expect_congr rfl fun i _ => by rw [add_right_comm,hw]

lemma inv_drift (d : ℕ) (hw : Invariant w W) : Invariant w (drift d W) := by
  intro x y
  refine expect_congr rfl fun p _ => expect_congr rfl fun u _ => ?_
  split
  · exact inv_shift _ (inv_shift _ (inv_shift _ (inv_shift _ hw))) x y
  rfl

lemma shift_pos (a : I → ZMod X) (hw : 0 ≤ W) : 0 ≤ shift a W :=
  fun _ => expect_nonneg fun _ _ => hw _

lemma drift_pos (d : ℕ) (hw : 0 ≤ W) : 0 ≤ drift d W := by
  intro x
  apply expect_nonneg
  intro p _
  apply expect_nonneg
  intro u _
  split
  · exact shift_pos _ (shift_pos _ (shift_pos _ (shift_pos _ hw))) x
  exact le_rfl

variable [NeZero X]

lemma drift_pair (d : ℕ) (f W : ZMod X → ℝ) : pair f (drift d W) =
    𝔼 p : Slot d, 𝔼 u : Slot d, if fromThree (amount p) (amount u) then
      pair (echoTwo f p) (echoTwo W u) else 0 := by
  simp only [pair,drift,mul_expect]
  rw [expect_comm]
  refine expect_congr rfl fun p _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun u _ => ?_
  by_cases h : fromThree (amount p) (amount u)
  · simp only [h,↓reduceIte]
    change pair f (counter p.2 (counter p.1 (echoTwo W u))) = pair _ _
    rw [counter,pair_adj,pair_symm,counter,pair_adj,pair_symm]
  simp [h]

lemma drift_symm (d : ℕ) (f W : ZMod X → ℝ) :
    pair f (drift d W) = pair W (drift d f) := by
  rw [drift_pair,drift_pair,expect_comm]
  refine expect_congr rfl fun p _ => expect_congr rfl fun u _ => ?_
  rw [pair_symm,fromThree_iff,fromThree_iff]
  simp only [ne_comm]
  split <;> simp_all only

omit [NeZero X] in
lemma drift_add (d : ℕ) (f W : ZMod X → ℝ) :
    drift d (f+W) = drift d f + drift d W := by
  funext x
  simp only [drift,Pi.add_apply,echoTwo,pulse,counter,map_add,←expect_add_distrib]
  refine expect_congr rfl fun p _ => expect_congr rfl fun u _ => ?_
  split <;> simp

theorem centered_cost (d : ℕ) (f W : ZMod X → ℝ) :
    runCost d (f+W) = runCost d f + runCost d W + 2 * pair f (drift d W) := by
  have hh : ∀ g : ZMod X → ℝ, runCost d g = pair g (drift d g) :=
    fun g => (drift_pair d g g).symm
  rw [hh,hh,hh,drift_add]
  have h := drift_symm d f W
  simp only [pair,Pi.add_apply,mul_add,add_mul,expect_add_distrib] at h ⊢
  linarith only [h]

end
end Linnik2.Blue

end

/- BlueRoll -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

lemma slide_le [NeZero n] (hn : n ≤ m) (hm : m ≤ 2*n) (hf : 0 ≤ f) (x : ZMod X) :
    slide n f x ≤ 2 * slide m f x := by
  let : NeZero m := ⟨(lt_of_lt_of_le (NeZero.pos n) hn).ne'⟩
  let a := fun i : ℕ => f (x + -((2^(i+1):ℕ):ZMod X))
  have hs : (n:ℝ)*slide n f x ≤ (m:ℝ)*slide m f x := by
    change (n:ℝ)*(𝔼 i : Fin n, a i.val) ≤ (m:ℝ)*(𝔼 i : Fin m, a i.val)
    rw [prefix_eq,prefix_eq]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => hf _)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos n) : 0 < (n:ℝ))
  rw [←mul_assoc,mul_comm _ (2:ℝ)]
  exact hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (shift_pos _ hf x))

lemma avg_pulse (f : ZMod X → ℝ) (d : ℕ) (x : ZMod X) :
    (𝔼 i : Fin d, pulse i f x) = slide (span d X * d) f x := by
  rw [slide,shift_at,←Fintype.expect_equiv (@finProdFinEquiv (span d X) d)
    (fun p => f (x+powerList X _ (finProdFinEquiv p))) _ (fun _ => rfl),avg_slots,expect_comm]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => congrArg f ?_
  change x + -ray X d (1*2^i.val) j = x + -((2^(i.val+d*j.val+1):ℕ):ZMod X)
  rw [ray,one_mul,add_assoc i.val,pow_add 2 i.val]

lemma pulse_le (hd : 0 < d) (hm : 0 < span d X) (hf : 0 ≤ f) (x : ZMod X) :
    (𝔼 i : Fin d, pulse i f x) ≤ 2 * shift (-(ray X 1 1)) f x := by
  have : NeZero (span d X*d) := ⟨(mul_pos hm hd).ne'⟩
  rw [avg_pulse,←slide_ray]
  obtain ⟨h₁,h₂⟩ := span_compare hd X
  have h₃ := Nat.le_mul_of_pos_left d hm
  exact slide_le h₁ (by omega) hf x

variable [NeZero X]

def Rolls (W f : ZMod X → ℝ) (C : ℝ) :=
  ∀ c : ZMod X, (𝔼 x, W x * f (x+c)^4) ≤ C

lemma Rolls.average [Nonempty I] {F : I → ZMod X → ℝ} (hw : 0 ≤ W)
    (hf : ∀ i, Rolls W (F i) C) : Rolls W (fun x => 𝔼 i, F i x) C := by
  intro c
  calc
    _ ≤ 𝔼 x, W x * (𝔼 i, F i (x+c)^4) := by
      refine expect_le_expect fun x _ => mul_le_mul_of_nonneg_left ?_ (hw x)
      simp only [show (4:ℕ) = 2*2 by decide,pow_mul]
      exact (pow_le_pow_left₀ (sq_nonneg _) (sq_avg _) 2).trans (sq_avg _)
    _ ≤ C := by
      simp only [mul_expect]
      rw [expect_comm]
      exact expect_le univ_nonempty fun i _ => hf i c

lemma Rolls.slider [Nonempty I] (a : I → ZMod X) (hw : 0 ≤ W) (hf : Rolls W f C) :
    Rolls W (shift a f) C := by
  apply Rolls.average (F:=fun i x => f (x+a i)) hw
  intro i c
  simp only [add_assoc]
  exact hf _

lemma Rolls.weaken (hw : 0 ≤ W) (hf : 0 ≤ f) (hl : f ≤ g) (hg : Rolls W g C) :
    Rolls W f C := by
  intro c
  refine le_trans (expect_le_expect fun x _ => ?_) (hg c)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hf _) (hl _) _) (hw _)

end
end Linnik2.Blue

end

/- BlueBillow -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

lemma transport_avg (a : I → ZMod X) (F : J → ZMod X → ℝ) :
    shift a (fun x => 𝔼 j, F j x) = fun x => 𝔼 j, shift a (F j) x := by
  funext x
  simp only [shift_at]
  rw [expect_comm]

variable [NeZero X]

theorem Rolls.drift_bound (hw : 0 ≤ W) (hd : 0 < d) (hm : 0 < span d X)
    (h : Rolls W (fun x => 𝔼 i : Fin d, pulse i W x) C) :
    Rolls W (drift d W) C := by
  let : NeZero d := ⟨hd.ne'⟩
  let : NeZero (span d X) := ⟨hm.ne'⟩
  let F := fun (p : Slot d) (i : Fin d) =>
    counter p.2 (counter p.1 (pulse i (fun x => 𝔼 j : Fin d, pulse j W x)))
  have hh : Rolls W (fun x => 𝔼 p, 𝔼 i, F p i x) C :=
    Rolls.average (F:=fun p x => 𝔼 i, F p i x) hw fun p =>
      Rolls.average (F:=F p) hw fun _ =>
        Rolls.slider _ hw (Rolls.slider _ hw (Rolls.slider _ hw h))
  refine Rolls.weaken hw (drift_pos d hw) ?_ hh
  intro x
  refine expect_le_expect fun p _ => ?_
  rw [avg_slots]
  simp only [F,counter,pulse,transport_avg]
  refine expect_le_expect fun i _ => expect_le_expect fun j _ => ?_
  split
  · exact le_rfl
  exact shift_pos _ (shift_pos _ (shift_pos _ (shift_pos _ hw))) x

open Strong.Origin Pier

theorem roll_base (hw : wheel q.factorial ∣ X) (hd : 0 < d) (hm : 0 < span d X)
    (h : ∀ c : ZMod X,
      (𝔼 x, returnTo (wheelRaw q X) c x * terrain q X 1 1 x ^ 4) ≤ C) :
    Rolls (wheelRaw q X) (fun x => 𝔼 i : Fin d, pulse i (wheelRaw q X) x) (16*C) := by
  have hn : 0 ≤ wheelRaw q X := raw_nn q X
  refine Rolls.weaken hn (fun x => expect_nonneg fun _ _ => shift_pos _ hn x)
    (g:=fun x => 2*terrain q X 1 1 x) (pulse_le hd hm hn) ?_
  intro c
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h c) (by norm_num : (0:ℝ) ≤ 16))
  rw [mul_expect]
  refine Fintype.expect_equiv (Equiv.addRight c) _ _ fun x => ?_
  simp only [returnTo,Equiv.coe_addRight,show c-(x+c) = -x by abel,raw_neg hw]
  ring

theorem drift_four :
    ∃ C : ℝ, 0 < C ∧ ∀ q d : ℕ, 0 < d → ∀ᶠ X : ℕ in atTop, ∀ [NeZero X],
      wheel q.factorial ∣ X →
      (𝔼 x, wheelRaw q X x * drift d (wheelRaw q X) x ^ 4) ≤ C := by
  obtain ⟨C,hC,h⟩ := moved_moment zero_lt_one zero_lt_one 4
  refine ⟨16*C,by positivity,fun q d hd => ?_⟩
  filter_upwards [h q q,(span_grows hd).eventually_gt_atTop 0] with X hX hm
  intro _ hw
  simpa only [add_zero] using (roll_base hw hd hm (hX hw hw)).drift_bound (raw_nn q X) hd hm 0

end
end Linnik2.Blue

end

/- BlueCell -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Strong.Origin
variable [NeZero w]

def cell (l : (ZMod w)ˣ) (x : ZMod X) := if (x.val : ZMod w) = ↑l then (w:ℝ) else 0

omit [NeZero w] in
lemma cell_nn (l : (ZMod w)ˣ) (x : ZMod X) : 0 ≤ cell l x := by
  unfold cell
  split <;> positivity

lemma cell_eq (l : (ZMod w)ˣ) : (cell l : ZMod X → ℝ) = color l * wheelWeight w X := by
  have hp : 0 < (w.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos w))
  funext x
  by_cases h : (x.val : ZMod w) = ↑l
  · have hc : w.Coprime x.val := ((ZMod.isUnit_iff_coprime _ _).mp (h.symm ▸ l.isUnit)).symm
    rw [cell,ite_eq_left h,Pi.mul_apply,color,paint,Int.cast_natCast,ite_eq_left h,mul_one,
      wheelWeight,ordinary,ite_eq_left hc]
    field_simp
  simp [cell,paint,color,h]

lemma cell_mean (w : ℕ) [NeZero w] (x : ZMod X) :
    (𝔼 l : (ZMod w)ˣ, cell l x) = wheelWeight w X x := by
  rw [Fintype.expect_eq_sum_div_card,ZMod.card_units_eq_totient,wheelWeight,ordinary]
  split
  · next h =>
    obtain ⟨l,hl⟩ := (ZMod.isUnit_iff_coprime _ _).mpr h.symm
    simp only [cell,←hl,Units.val_inj]
    simp
  next h =>
    have hh (l : (ZMod w)ˣ) : (x.val : ZMod w) ≠ ↑l := by
      intro e
      exact h ((ZMod.isUnit_iff_coprime _ _).mp (e.symm ▸ l.isUnit)).symm
    simp [cell,hh]

lemma cell_take (l : (ZMod w)ˣ) [NeZero X] (hf : Invariant w f) (x : ZMod X) :
    cell l x * f x = cell l x * f (l.val.val:ℕ) := by
  unfold cell
  split
  · next h =>
    have he := congrArg ZMod.val h
    rw [ZMod.val_natCast] at he
    rw [inv_at hf x,he]
  simp

lemma cell_mass [NeZero X] (hw : w ∣ X) (l : (ZMod w)ˣ) : (𝔼 x : ZMod X, cell l x) = 1 := by
  obtain ⟨n,rfl⟩ := hw
  have : NeZero n := ⟨right_ne_zero_of_mul (NeZero.ne (w*n))⟩
  have hw : 0 < (w:ℝ) := Nat.cast_pos.mpr (NeZero.pos w)
  have hp : 0 < (w.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos w))
  rw [cell_eq]
  simp only [Pi.mul_apply,color,mul_assoc,tint,←mul_expect]
  change (w.totient:ℝ) * localMass w l.val.val (wheelWeight w (w*n)) = 1
  rw [wheel_class (N:=n) (⟨l.val.val,l.val.val_lt⟩ : Fin w),ordinary,
    ite_eq_left (ZMod.val_coe_unit_coprime l).symm]
  field_simp

end
end Linnik2.Blue

end

/- BlueTame -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Strong.Origin
variable [NeZero w] [NeZero X]

lemma cell_pair (w : ℕ) [NeZero w] (f g : ZMod X → ℝ) :
    pair (wheelWeight w X * f) g = 𝔼 l : (ZMod w)ˣ, pair (cell l * f) g := by
  simp only [pair,Pi.mul_apply]
  conv_rhs => rw [expect_comm]
  simp only [←expect_mul,cell_mean]

lemma cell_conditional (l : (ZMod w)ˣ) (f : ZMod X → ℝ) (hg : Invariant w g) :
    pair (cell l * f) g = pair (cell l) f * g (l.val.val:ℕ) := by
  rw [pair,pair,expect_mul]
  refine expect_congr rfl fun x _ => ?_
  rw [Pi.mul_apply,mul_right_comm,cell_take l hg,mul_right_comm]

omit [NeZero X] in
lemma small_error_mean {e : (ZMod w)ˣ → ℝ} (he : SmallError ε e) : (𝔼 l, e l) ≤ ε := by
  rw [Fintype.expect_eq_sum_div_card,ZMod.card_units_eq_totient,
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos w))),mul_comm]
  exact he.2

lemma cell_tame {e : (ZMod w)ˣ → ℝ} (he : SmallError ε e)
    (hf : ∀ l : (ZMod w)ˣ, pair (cell l) f ≤ e l)
    (hg : Invariant w g) (hn : 0 ≤ g) (hh : ∀ x, g x ≤ A) :
    pair (wheelWeight w X * f) g ≤ ε*A := by
  rw [cell_pair]
  have hp : 0 ≤ A := (hn 0).trans (hh _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (small_error_mean he) hp)
  rw [expect_mul]
  refine expect_le_expect fun l _ => ?_
  rw [cell_conditional l f hg]
  exact mul_le_mul_of_nonneg_right (hf l) (hn _) |>.trans
    (mul_le_mul_of_nonneg_left (hh _) (he.1 _))

omit [NeZero w] [NeZero X] in
lemma trim_real (h : 0 ≤ A) (u v : ℝ) :
    A * u * (v - min A v) ≤ u^2+v^4 := by
  rcases le_total v A with hv|hv
  · rw [min_eq_right hv,sub_self,mul_zero]
    positivity
  rw [min_eq_left hv]
  rcases le_total u 0 with hu|hu
  · refine le_trans (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h hu)
      (sub_nonneg.mpr hv)) (by positivity)
  have ha := mul_le_mul_of_nonneg_left (show A*(v-A) ≤ v^2 by nlinarith [sq_nonneg (v-A)]) hu
  nlinarith only [ha,sq_nonneg (u-v^2),sq_nonneg u,sq_nonneg (v^2)]

omit [NeZero w] in
lemma trim_cross (hw : 0 ≤ W) (h : 0 ≤ A) (f g : ZMod X → ℝ) :
    A*(pair (W*f) g - pair (W*f) (fun x => min A (g x))) ≤
      wsize W f + (𝔼 x, W x * g x ^ 4) := by
  simp only [pair,Pi.mul_apply,wsize,←expect_sub_distrib,mul_expect,←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (trim_real h (f x) (g x)) (hw x)]

end
end Linnik2.Blue

end

/- BlueRest -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Strong.Origin
open Finch.Pecan (coat_size)

lemma cell_measured {r : ι} [NeZero (wheel q.factorial)] (hd : wheel q.factorial ∣ x.modulus)
    (hm : SmallError ε (fun l : (ZMod (wheel q.factorial))ˣ =>
      |pair (tinted l q x) (fields L₁ r x)-localShare l entire x|))
    {g : x.Func} (hg : Invariant (wheel q.factorial) g) (hn : 0 ≤ g) (ha : ∀ y, g y ≤ A) :
    pair (fixedWeight q x * L₁ r x) g ≤ ε*A := by
  have he (l : (ZMod (wheel q.factorial))ˣ) : tinted l q x = cell l := by
    rw [cell_eq,tinted,fixedWeight,raw_eq_weight]
  rw [fixedWeight,raw_eq_weight]
  refine cell_tame hm (fun l => ?_) hg hn ha
  rw [he]
  have hu : pair (cell l) (fields L₁ r x) = pair (cell l) (L₁ r x) + 1 := by
    simp only [fields,pair,Pi.add_apply,Pi.one_apply,mul_add,mul_one,
      expect_add_distrib,cell_mass hd]
  rw [hu]
  exact le_trans (by linarith only [(share01 l entire x).2]) (le_abs_self _)

theorem rest_small [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (he : 0 < ε) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      pair (fixedWeight q x * L₁ j x) (drift q.factorial (fixedWeight q x)) ≤ ε := by
  obtain ⟨C,hC,hb⟩ := drift_four
  let R := (6+C)/(ε/2)
  have hR : 0 < R := by unfold R;positivity
  filter_upwards [coat_size h hv,h.uniform_mean hv (Nat.succ_pos k)
    (div_pos (half_pos he) hR)] with j hj hj'
  filter_upwards [hj,hj'] with q hq hq'
  let w := wheel q.factorial
  have : NeZero w := ⟨(wheel_pos (Nat.factorial_pos q)).ne'⟩
  filter_upwards [hq,hq' w dvd_rfl,(o.tends.eventually_ge_atTop q).filter_mono hv,
    (o.space_tends.eventually (hb q q.factorial (Nat.factorial_pos q))).filter_mono hv]
    with x hx hm hn hd
  have hw : wheel q.factorial ∣ x.modulus := (wheel_chain hn).trans (dvd_mul_right _ x.period)
  let g := drift q.factorial (fixedWeight q x)
  have hi : Invariant w g := inv_drift _ (raw_inv hw)
  have hh : 0 ≤ g := drift_pos _ (raw_nn q _)
  have hb' := cell_measured (A:=R) hw hm (g:=fun y => min R (g y))
    (fun y z => by dsimp;rw [hi]) (fun y => le_min hR.le (hh y)) (fun _ => min_le_left ..)
  rw [div_mul_cancel₀ _ hR.ne'] at hb'
  have ht := trim_cross (W:=fixedWeight q x) (raw_nn q _) hR.le (L₁ j x) g
  have hf := hx 1 ⟨cube.mpr (fun _ => by simp),fun _ _ => rfl⟩
  rw [one_mul] at hf
  have hs := ht.trans (add_le_add hf (hd hw))
  have ha : R*(ε/2) = 6+C := div_mul_cancel₀ _ (half_pos he).ne'
  rw [←ha] at hs
  have hs' := le_of_mul_le_mul_left hs hR
  change pair (fixedWeight q x * L₁ j x) g ≤ ε
  linarith only [hs',hb']

end
end Linnik2.Blue

end

/- BlueCore -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

def CoreStep (C : ℝ) (k : ℕ) :=
  ∀ {ι : Type} {ℱ : Filter ι} [NeBot ℱ] {L₁ : ι → FieldAt}
    {𝒱 : Ultrafilter Sample} {o : Run 2 (k+1) neutral 0.5},
    ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁ → (𝒱 : Filter Sample) ≤ o.models →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱,
      runCost q.factorial (fixedWeight q x * L₁ j x) ≤
        C * runCost q.factorial (fixedWeight q x) + ε

theorem CoreStep.toExact (h : CoreStep C k) : ExactStep (1+C) k := by
  intro ι ℱ _ L₁ 𝒱 o hL hv ε he
  filter_upwards [h hL hv _ (half_pos he),rest_small hL hv (half_pos (half_pos he))] with j hj h₁
  filter_upwards [hj,h₁] with q hq h₂
  filter_upwards [hq,h₂] with x hx ht
  rw [fixedPrime,fields,Pi.add_apply,Pi.one_apply,mul_add,mul_one,centered_cost]
  linarith only [hx,ht]

theorem CoreStep.done (h : CoreStep C k) (hc : 0 ≤ C) (hC : C < 7/8)
    (hk : 16384 < k+1) (h₂ : 2*exponent (Vertex (Bool × Unit)) < k+1) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    sides (Nat.log 2 N / 20) (actual N) ≤
      (15/8 : ℝ)*N*sides (Nat.log 2 N / 20) KcDev.SingularWheel.S :=
  ExactStep.done h.toExact (by linarith) (by linarith) hk h₂

end
end Linnik2.Blue

end

/- OreTag -/
section
namespace Linnik2.Finch.Ore
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

namespace Amp
end Amp

namespace Chord

end Chord

namespace Tag

end Tag

def cash (F : Tag → ℝ) (l : Poly) : ℝ :=
  (l.map fun t => (t.2:ℝ) * F t.1).sum

end
end Linnik2.Finch.Ore

end

/- OreData -/
section
namespace Linnik2.Finch.Ore
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

def charge (D : Data) (k : ℤ) := bill D.z + total (target k ++ D.poly)

theorem trivial_check : total (target 314) = 6908 := by decide +kernel

end
end Linnik2.Finch.Ore

end

/- OreGold -/
section
namespace Linnik2.Finch.Ore.OreGold
noncomputable section

end
end Linnik2.Finch.Ore.OreGold

end

/- OreFin -/
section
namespace Linnik2.Finch.Ore
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

lemma dot_formula (a b : Coeff) (hn : a.length ≤ n) :
    dot a b = ∑ i : Fin n, a.getD i 0 * b.getD i 0 := by
  induction n generalizing a b with
  | zero =>
    have he : a = [] := List.length_eq_zero_iff.mp (by omega)
    rw [he]
    cases b <;> simp [dot]
  | succ n ih =>
    cases a with
    | nil => cases b <;> simp [dot]
    | cons x a =>
      cases b with
      | nil => simp [dot]
      | cons y b =>
        rw [Fin.sum_univ_succ,dot,ih a b (by simpa using hn)]
        simp

lemma sum_list {I R : Type} [AddCommMonoid R] (a : List I) (f : I → R) :
    (a.map f).sum = ∑ i : Fin a.length, f (a.get i) := by
  rw [←List.sum_ofFn]
  change _ = (List.ofFn (f ∘ a.get)).sum
  rw [← List.map_ofFn,List.ofFn_get]

lemma panel_cap (A : Panel) : ∃ m, ∀ a ∈ A, a.2.length ≤ m := by
  refine ⟨(A.map fun a => a.2.length).sum,fun a ha => ?_⟩
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem ha)

def entry (a : Coeff) (i : Fin n) : ℂ := (a.getD i 0:ℤ)

lemma dot_entry (a b : Coeff) (ha : a.length ≤ n) :
    (dot a b : ℂ) = ∑ i : Fin n, entry a i * conj (entry b i) := by
  rw [dot_formula _ _ ha]
  simp [entry]

end
end Linnik2.Finch.Ore

end

/- OreBlend -/
section
namespace Linnik2.Finch.Ore
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {l r : Poly}

lemma cash_nil (F : Tag → ℝ) : cash F [] = 0 := by simp [cash]

lemma cash_cons (F : Tag → ℝ) (u : Tag × ℤ) (l : Poly) :
    cash F (u::l) = (u.2:ℝ)*F u.1 + cash F l := by simp [cash]

lemma cash_append (F : Tag → ℝ) (l r : Poly) :
    cash F (l ++ r) = cash F l + cash F r := by simp [cash]

lemma cash_join (F : Tag → ℝ) (u : Tag × ℤ) (l : Poly) :
    cash F (join u l) = (u.2:ℝ)*F u.1 + cash F l := by
  cases l with
  | nil => rw [join,cash_cons]
  | cons v t =>
    rw [join]
    split
    · next h => rw [cash_cons,cash_cons,h,Int.cast_add,add_mul,add_assoc]
    rw [cash_cons]

lemma cash_blend (F : Tag → ℝ) (l : Poly) : cash F (blend l) = cash F l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [show blend (u::l) = join u (blend l) by rfl,cash_join,ih,cash_cons]

lemma cash_weave (F : Tag → ℝ) (n : ℕ) (l r : Poly) :
    cash F (weave n l r) = cash F l + cash F r := by
  induction n generalizing l r with
  | zero => rw [weave,cash_append]
  | succ n ih =>
    cases l with
    | nil => rw [weave,cash_nil,zero_add]
    | cons u l =>
      cases r with
      | nil => simp [weave,cash_nil]
      | cons v r =>
        rw [weave]
        split
        · rw [cash_cons,ih,←add_assoc,cash_cons F u]
        rw [cash_cons,ih,add_left_comm,cash_cons F v]

lemma cash_blocks (F : Tag → ℝ) (n : ℕ) (A : List Poly) :
    cash F (blocks n A).flatten = cash F A.flatten := by
  induction A using blocks.induct with
  | case1 l r more ih =>
    rw [blocks,List.flatten_cons,List.flatten_cons,List.flatten_cons,cash_append,
      cash_weave,ih,cash_append,cash_append,add_assoc]
  | case2 a h =>
    cases a with
    | nil => rfl
    | cons l a =>
      cases a with
      | nil => rfl
      | cons r t => exact (h l r t rfl).elim

lemma cash_chain (F : Tag → ℝ) (n : ℕ) (A : List Poly) :
    cash F (chain n A).flatten = cash F A.flatten := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain,cash_blocks,ih]

lemma cash_canon (F : Tag → ℝ) (l : Poly) : cash F (canon l) = cash F (l.map fixed) := by
  rw [canon,cash_blend,natural,cash_chain]
  generalize l.map fixed = r
  have h : (r.map fun x => [x]).flatten = r := by induction r <;> simp_all
  rw [h]

end
end Linnik2.Finch.Ore

end

/- OrePanel -/
section
namespace Linnik2.Finch.Ore
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

def vector (n : ℕ) (F : Tag → ℂ) (A : Panel) (i : Fin n) :=
  ∑ j : Fin A.length, entry (A.get j).2 i * F (A.get j).1

def Exact (F : Tag → ℂ) := ∀ t u : Tag, F (t.minus u) = F t * conj (F u)
def Wide (A : Panel) (n : ℕ) := ∀ a ∈ A, a.2.length ≤ n

lemma cash_flat {I : Type} (F : Tag → ℝ) (g : I → Poly) (l : List I) :
    cash F (l.flatMap g) = ∑ i : Fin l.length, cash F (g (l.get i)) := by
  rw [← sum_list l (fun x => cash F (g x))]
  induction l with
  | nil => rfl
  | cons u l ih => rw [List.flatMap_cons,cash_append,ih,List.map_cons,List.sum_cons]

lemma cash_pairs (F : Tag → ℝ) (A B : Panel) (k : ℤ) :
    cash F (pairs A B k) = ∑ i : Fin A.length, ∑ j : Fin B.length,
      ((k:ℝ)*(dot (A.get i).2 (B.get j).2:ℝ))*F ((A.get i).1.minus (B.get j).1) := by
  rw [pairs,cash_flat]
  refine sum_congr rfl fun i _ => ?_
  rw [cash,List.map_map,sum_list]
  simp

lemma panel_pairs {F : Tag → ℂ} (hF : Exact F)
    {A : Panel} (ha : Wide A n) (B : Panel) (k : ℤ) :
    cash (fun u => (F u).re) (pairs A B k) =
      (k:ℝ)*(∑ i, vector n F A i * conj (vector n F B i)).re := by
  rw [cash_pairs]
  simp only [vector,map_sum,map_mul,sum_mul]
  simp only [mul_sum]
  rw [sum_comm (f:=fun i j => ∑ r : Fin B.length, entry (A.get j).2 i *
    F (A.get j).1 * (conj (entry (B.get r).2 i) * conj (F (B.get r).1)))]
  rw [Complex.re_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_assoc,hF,← Complex.re_ofReal_mul]
  congr 2
  rw [Complex.ofReal_intCast,dot_entry _ _ (ha _ (List.get_mem A j)),sum_mul]
  refine sum_congr rfl fun i _ => ?_
  ring

lemma panel_norm {F : Tag → ℂ} (hF : Exact F) {A : Panel} (ha : Wide A n) :
    cash (fun u => (F u).re) (row A) = spend (vector n F A) := by
  rw [row,panel_pairs hF ha,Int.cast_one,one_mul,Complex.re_sum]
  simp only [spend,square_real]

end
end Linnik2.Finch.Ore

end

/- OreStrip -/
section
namespace Linnik2.Finch.Ore
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

abbrev Pick := Coeff × Coeff → Coeff

def choose (Z : Strip) (s : Pick) : Panel := Z.map fun u => (u.1, s u.2)

def feed (n : ℕ) (Z : Strip) (s : Pick) (i : Fin n) (j : Fin Z.length) :=
  entry (s (Z.get j).2) i

lemma feed_vector (n : ℕ) (Z : Strip) (s : Pick) (F : Tag → ℂ) (i : Fin n) :
    vector n F (choose Z s) i = ∑ j, feed n Z s i j * F (Z.get j).1 := by
  unfold vector feed
  rw [←sum_list (choose Z s) (fun u => entry u.2 i * F u.1), choose,List.map_map,sum_list]
  rfl

lemma feed_col {Z : Strip} {s : Pick} (h : Wide (choose Z s) n) (i j : Fin Z.length) :
    col (feed n Z s) i j = (dot (s (Z.get i).2) (s (Z.get j).2) : ℂ) := by
  exact (dot_entry _ _ (h _ (List.mem_map_of_mem (List.get_mem Z i)))).symm

lemma feed_bill {Z : Strip} (hl : Wide (left Z) n) (hr : Wide (right Z) n) :
    ∑ i, weight (feed n Z Prod.fst) (feed n Z Prod.snd) i = (bill Z : ℝ) := by
  rw [bill,sum_list,Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_list,Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [both,feed_col (s:=Prod.fst) hl,feed_col (s:=Prod.snd) hr,←Int.cast_add,
    ←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,Int.cast_abs]

lemma feed_part {F : Tag → ℂ} (hF : Exact F)
    {A : Panel} (ha : Wide A n) {Z : Strip} {s : Pick} (hs : Wide (choose Z s) n) :
    cash (fun u => (F u).re) (row A ++ pairs (choose Z s) A 2) =
      part (vector n F A) (feed n Z s) (fun j => F (Z.get j).1) := by
  rw [cash_append,panel_norm hF ha,panel_pairs hF hs,Int.cast_ofNat,part,contact]
  simp only [feed_vector,mul_comm _ (conj (vector n F A _))]

end
end Linnik2.Finch.Ore

end

/- OrePay -/
section
namespace Linnik2.Finch.Ore
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

abbrev Measure (N : ℕ) := Tag → ZMod N → ZMod N → ℝ

def takeC (f : ZMod N → ZMod N → ℝ) (x y : ZMod N) : ℂ := f x y
def pay (F : Measure N) (l : Poly) (x y : ZMod N) :=
  Complex.ofReal (cash (fun u => F u x y) l)

def tolls : Poly → ℝ
  | [] => 0
  | u :: l => 2*(|(u.2:ℝ)| + tolls l)

omit [NeZero N] in
lemma pay_cons (F : Measure N) (u : Tag × ℤ) (l : Poly) :
    pay F (u::l) = (u.2:ℂ) • takeC (F u.1) + pay F l := by
  funext x y
  simp [pay,cash_cons,takeC]

omit [NeZero N] in
lemma pay_add (F : Measure N) (l r : Poly) :
    pay F (l++r) = pay F l + pay F r := by
  funext x y
  simp [pay,cash_append]

lemma good_entry {F : Measure N} (h : ∀ u, Seal S T (takeC (F u)) 1)
    (he : ∀ x y, F Tag.neutral x y = 1) (u : Tag × ℤ) :
    Mark S T ((u.2:ℂ) • takeC (F u.1)) (faceValue u:ℝ) |(u.2:ℝ)| := by
  rw [faceValue]
  split
  · next hu =>
    convert Mark.constant S T (u.2:ℝ) using 1
    funext x y
    simp [takeC,hu,he]
  have hh := (h u.1).scale (u.2:ℂ)
  rw [mul_one,←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,
    Complex.ofReal_intCast] at hh
  rw [Int.cast_abs]
  exact (Mark.base hh).relax le_rfl (abs_nonneg _)

lemma good (l : Poly) {F : Measure N} (h : ∀ u, Seal S T (takeC (F u)) 1)
    (he : ∀ x y, F Tag.neutral x y = 1) :
    Mark S T (pay F l) ((l.map faceValue).sum:ℝ) (tolls l) := by
  induction l with
  | nil =>
    have hz : pay F [] = 0 := by funext x y; simp [pay,cash_nil]
    rw [hz,List.map_nil,List.sum_nil,Int.cast_zero,tolls]
    exact Mark.base (Finch.zero ..)
  | cons u l ih =>
    rw [pay_cons,List.map_cons,List.sum_cons,Int.cast_add,tolls]
    exact (good_entry h he u).add ih

end
end Linnik2.Finch.Ore

end

/- OreLayer -/
section
namespace Linnik2.Finch.Ore
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {H : ZMod N → ZMod N → Tag → ℂ} {A : Panel} {D : Data}

structure Layer (H : ZMod N → ZMod N → Tag → ℂ) : Prop where
  exact : ∀ x y, Exact (H x y)
  unit : ∀ x y u, ‖H x y u‖ ≤ 1
  first : ∀ x y u, u.y = u.z → H x y u = H x 0 u
  second : ∀ x y u, u.z = 0 → H x y u = H 0 y u
  third : ∃ f : Tag → ZMod N, ∀ x y u, u.y = 0 →
    H x y u = H 0 0 u * stdAddChar ((x-y)*f u)

def bound (n : ℕ) (A : Panel) :=
  ∑ i : Fin n, ∑ j : Fin A.length, ‖entry (A.get j).2 i‖

def meter (H : ZMod N → ZMod N → Tag → ℂ) : Measure N :=
  fun u x y => (H x y u).re

lemma bound_nn (n : ℕ) (A : Panel) : 0 ≤ bound n A := by
  unfold bound
  positivity

lemma Layer.point (h : Layer H) (A : Panel) (x y : ZMod N) (i : Fin n) :
    ‖vector n (H x y) A i‖ ≤ bound n A := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b:=∑ j : Fin A.length, ‖entry (A.get j).2 i‖) (sum_le_sum (fun j _ => ?_)) ?_
  · exact (norm_mul _ _).le.trans (mul_le_of_le_one_right (norm_nonneg _) (h.unit ..))
  exact single_le_sum (f:=fun i : Fin n => ∑ j : Fin A.length, ‖entry (A.get j).2 i‖)
    (fun _ _ => by positivity) (mem_univ _)

lemma Layer.spend (h : Layer H) (A : Panel) (x y : ZMod N) (n : ℕ) :
    Oar.spend (vector n (H x y) A) ≤ n * bound n A ^ 2 := by
  simpa [Oar.spend] using sum_le_sum (s:=univ) (fun i (_ : i ∈ (univ : Finset (Fin n))) =>
    pow_le_pow_left₀ (norm_nonneg _) (h.point A x y i) 2)

lemma Layer.irregular (h : Layer H) (ha : ∀ a ∈ A, a.1.y = a.1.z ∨ a.1.z = 0)
    (x y : ZMod N) (i : Fin n) :
    vector n (H x 0) A i - (vector n (H 0 0) A i - vector n (H 0 y) A i) =
      vector n (H x y) A i := by
  simp only [vector,←sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases ha _ (List.get_mem A j) with hj|hj
  · rw [h.first x y _ hj,h.first 0 y _ hj,sub_self,sub_zero]
  rw [h.second x y _ hj,h.second x 0 _ hj,sub_sub_cancel]

end
end Linnik2.Finch.Ore

end

/- OreMixed -/
section
namespace Linnik2.Finch.Ore
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {H : ZMod N → ZMod N → Tag → ℂ} {A : Panel} {D : Data}

/-- A price, uniform in the order and all phases in the layer. -/
def Valid (l : Poly) (r : ℝ) :=
  ∃ a : ℝ, ∀ {N : ℕ} [NeZero N] (S T : Set (ZMod N))
    {H : ZMod N → ZMod N → Tag → ℂ}, Layer H → Mark S T (-(pay (meter H) l)) r a

lemma Valid.add {l k : Poly} (hl : Valid l r) (hk : Valid k s) :
    Valid (l ++ k) (r+s) := by
  obtain ⟨a,ha⟩ := hl
  obtain ⟨b,hb⟩ := hk
  refine ⟨2*(a+b),?_⟩
  intro N _ S T H h
  rw [pay_add,neg_add]
  exact (ha S T h).add (hb S T h)

lemma Valid.nil : Valid [] 0 := by
  refine ⟨0,?_⟩
  intro N _ S T H _
  have hz : pay (meter H) [] = 0 := by funext x y; simp [pay,cash_nil]
  rw [hz,neg_zero]
  exact Mark.base (Finch.zero ..)

lemma mixed (ha : ∀ a ∈ A, a.1.y = a.1.z ∨ a.1.z = 0) :
    Valid (row A) 0 := by
  obtain ⟨m,hm⟩ := panel_cap A
  let b := bound m A
  have hb : 0 ≤ b := bound_nn _ _
  refine ⟨4^(univ : Finset (Fin m)).card*(8*(b+b)^4),?_⟩
  intro N _ S T H h
  let f (i : Fin m) (x : ZMod N) := vector m (H x 0) A i
  let g (i : Fin m) (y : ZMod N) := vector m (H 0 0) A i - vector m (H 0 y) A i
  have hf (i : Fin m) (x : ZMod N) (_ : x ∈ S) : ‖f i x‖ ≤ b+b :=
    (h.point A x 0 i).trans (le_add_of_nonneg_right hb)
  have hg (i : Fin m) (y : ZMod N) (_ : y ∈ T) : ‖g i y‖ ≤ b+b :=
    (norm_sub_le ..).trans (add_le_add (h.point _ _ _ _) (h.point _ _ _ _))
  have hs := Mark.finite (u:=univ) (f:=fun i x y => Complex.ofReal (-‖f i x-g i y‖^2))
    (g:=fun _ => 0) (fun i _ => Oar.square _ _ (hf i) (hg i)) (by positivity)
  rw [sum_const_zero] at hs
  convert hs using 1
  funext x y
  simp only [pay,meter,Pi.neg_apply,panel_norm (h.exact x y) (show Wide A m from hm),
    Finset.sum_apply,f,g,h.irregular ha,Oar.spend,Complex.ofReal_sum,Complex.ofReal_neg,
    sum_neg_distrib]

lemma many_mixed (w : List Panel)
    (hw : ∀ A ∈ w, ∀ a ∈ A, a.1.y = a.1.z ∨ a.1.z = 0) :
    Valid (w.flatMap row) 0 := by
  induction w with
  | nil => exact Valid.nil
  | cons A l ih =>
    rw [List.flatMap_cons]
    simpa only [add_zero] using (mixed (hw A (List.mem_cons_self ..))).add
      (ih fun u hu => hw u (List.mem_cons_of_mem _ hu))

end
end Linnik2.Finch.Ore

end

/- OreBank -/
section
namespace Linnik2.Finch.Ore
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {H : ZMod N → ZMod N → Tag → ℂ} {A : Panel} {D : Data}

lemma vector_eq {F G : Tag → ℂ} (h : ∀ a ∈ A, F a.1 = G a.1) (n : ℕ) :
    vector n F A = vector n G A := by
  funext i
  exact sum_congr rfl fun j _ => by rw [h _ (List.get_mem A j)]

lemma enough (X Y : Panel) (Z : Strip) :
    ∃ n, Wide X n ∧ Wide Y n ∧ Wide (left Z) n ∧ Wide (right Z) n := by
  obtain ⟨n,h⟩ := panel_cap (X ++ Y ++ left Z ++ right Z)
  refine ⟨n,?_⟩
  unfold Wide
  simp only [List.forall_mem_append] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

def bank (X Y : Panel) (Z : Strip) :=
  (row X ++ pairs (left Z) X 2) ++ (row Y ++ pairs (right Z) Y 2)

theorem parts_le {A U : Type} [Fintype A] [Fintype U] {D : A → U → ℂ} {V : B → U → ℂ} {Z : U → ℂ} (ha : 1 ≤ a) {f : ZMod N → A → ℂ} {g : ZMod N → B → ℂ}
    (hf : ∀ x ∈ S, spend (f x) ≤ a) (hg : ∀ y ∈ T, spend (g y) ≤ a)
    (hw : ∑ i, weight D V i ≤ a) (hZ : ∀ j, ‖Z j‖ ≤ 1) (e : U → ZMod N) :
    Mark S T (fun x y => Complex.ofReal (-(part (f x) D (lane Z e (x-y)) +
        part (g y) V (lane Z e (x-y))))) (∑ i, weight D V i) (3 * toll a) := by
  have ht : ∑ i, weight (phaseCol D Z) (phaseCol V Z) i ≤ ∑ i, weight D V i := by
    refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    simp only [both,phase_col,←add_mul,norm_mul,RCLike.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) (hZ _)).trans (hZ _))
  have h := real_mark ha (α:=front f) (β:=front g) (D:=phaseCol D Z) (V:=phaseCol V Z)
    (fun x hx => by rw [front_cost]; exact hf x hx)
    (fun y hy => by rw [front_cost]; exact hg y hy)
    (ht.trans hw) (fun _ => e)
  convert h.relax ht le_rfl using 1
  funext x y
  simp only [front_cost,wake,front_beam,expect_const univ_nonempty,Complex.add_re,
    Complex.neg_re,part]
  congr 1
  ring

lemma bank_valid {X Y : Panel} {Z : Strip} (hx : ∀ a ∈ X, a.1.y = a.1.z)
    (hy : ∀ a ∈ Y, a.1.z = 0) (hz : ∀ a ∈ Z, a.1.y = 0) :
    Valid (bank X Y Z) (bill Z:ℝ) := by
  obtain ⟨n,hX,hY,hl,hr⟩ := enough X Y Z
  let a := max (max (1:ℝ) (bill Z)) (max (n*bound n X^2) (n*bound n Y^2))
  have ha : 1 ≤ a := le_max_of_le_left (le_max_left ..)
  have hw : ∑ i, weight (feed n Z Prod.fst) (feed n Z Prod.snd) i ≤ a := by
    rw [feed_bill hl hr]
    exact le_max_of_le_left (le_max_right ..)
  refine ⟨3 * toll a,?_⟩
  intro N _ S T H h
  obtain ⟨f,hf⟩ := h.third
  have hs := parts_le ha (S:=S) (T:=T)
    (f:=fun x => vector n (H x 0) X) (g:=fun y => vector n (H 0 y) Y)
    (fun x _ => (h.spend X x 0 n).trans (le_max_of_le_right (le_max_left ..)))
    (fun y _ => (h.spend Y 0 y n).trans (le_max_of_le_right (le_max_right ..)))
    hw (Z:=fun j => H 0 0 (Z.get j).1) (fun j => h.unit ..) (fun j => f (Z.get j).1)
  rw [feed_bill hl hr] at hs
  convert hs using 1
  funext x y
  have h₁ : vector n (H x y) X = vector n (H x 0) X :=
    vector_eq (fun u hu => h.first x y _ (hx u hu)) n
  have h₂ : vector n (H x y) Y = vector n (H 0 y) Y :=
    vector_eq (fun u hu => h.second x y _ (hy u hu)) n
  have h₃ : (fun j => H x y (Z.get j).1) =
      lane (fun j => H 0 0 (Z.get j).1) (fun j => f (Z.get j).1) (x-y) := by
    funext j
    exact hf x y _ (hz _ (List.get_mem _ j))
  change -(Complex.ofReal (cash (fun u => (H x y u).re) (bank X Y Z))) = _
  rw [bank,cash_append]
  unfold left right
  rw [←Complex.ofReal_neg]
  change Complex.ofReal (-(cash _ (row X ++ pairs (choose Z Prod.fst) X 2) +
    cash _ (row Y ++ pairs (choose Z Prod.snd) Y 2))) = _
  rw [feed_part (h.exact x y) hX hl,feed_part (h.exact x y) hY hr,h₁,h₂,h₃]

lemma checked (hc : D.check = true) :
    Valid D.poly (bill D.z:ℝ) := by
  simp only [Data.check,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,Bool.or_eq_true] at hc
  simpa only [Data.poly,bank,add_zero] using (bank_valid hc.1.1.1 hc.1.1.2 hc.1.2).add (many_mixed D.w hc.2)

end
end Linnik2.Finch.Ore

end

/- MetreChord -/
section
namespace Linnik2.Finch.Metre
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

abbrev Note := ℂ × ℝ
def OK (p : Note) := ‖p.1‖ = 1 ∧ p.2 ∈ Set.Icc (0:ℝ) 1

variable {P R : ℕ → Note} {j k M X h : ℕ}

def play (P : ℕ → Note) (j : ℕ) (v : Chord) :=
  (P j).1 ^ v.a * (P (j+1)).1 ^ v.b * (P (j+2)).1 ^ v.c * (P (j+3)).1 ^ v.d * (P (j+4)).1 ^ v.e

lemma play_unit (hp : ∀ j, OK (P j)) (j : ℕ) (v : Chord) :
    ‖play P j v‖ = 1 := by
  simp [play,norm_zpow,fun i => (hp i).1]

lemma play_neg (hp : ∀ j, OK (P j)) (j : ℕ) (v : Chord) :
    play P j v.neg = conj (play P j v) := by
  simp only [play,Chord.neg,zpow_neg,←mul_inv]
  exact Complex.inv_eq_conj (play_unit hp j v)

lemma play_minus (hp : ∀ j, OK (P j)) (j : ℕ) (u v : Chord) :
    play P j (u.minus v) = play P j u * conj (play P j v) := by
  have hn (k : ℕ) : (P k).1 ≠ 0 := norm_ne_zero_iff.mp (by rw [(hp k).1]; norm_num)
  rw [←play_neg hp]
  simp only [play,Chord.minus,Chord.neg,zpow_sub₀ (hn _),zpow_neg]
  ring

lemma play_tail (P : ℕ → Note) (j : ℕ) {u : Chord} (h : u.a = 0) :
    play P j u = play P (j+1) u.tail := by
  simp [play,Chord.tail,h]

def level (P : ℕ → Note) (j : ℕ) (u : Amp) : ℝ :=
  (P j).2 ^ u.a * (P (j+1)).2 ^ u.b * (P (j+2)).2 ^ u.c

lemma level_add (P : ℕ → Note) (j : ℕ) (u v : Amp) :
    level P j (u.add v) = level P j u * level P j v := by
  simp only [level,Amp.add,pow_add]
  ring

lemma level_tail (P : ℕ → Note) (j : ℕ) {u : Amp} (h : u.a = 0) :
    level P j u = level P (j+1) u.tail := by
  simp [level,Amp.tail,h]

lemma level_le (hp : ∀ j, OK (P j)) (j : ℕ) (u : Amp) :
    ‖(level P j u : ℂ)‖ ≤ 1 := by
  have h (k n : ℕ) : |(P k).2^n| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg (hp k).2.1 _)]
    exact pow_le_one₀ (hp k).2.1 (hp k).2.2
  rw [Complex.norm_real,Real.norm_eq_abs,level,abs_mul,abs_mul]
  refine (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (h ..)).trans ?_
  exact (mul_le_of_le_one_right (abs_nonneg _) (h ..)).trans (h ..)

def tag (P R : ℕ → Note) (j : ℕ) (u : Tag) := play P j u.p * play R j u.q * level P j u.b * level R j u.d

lemma tag_unit (hp : ∀ j, OK (P j)) (hr : ∀ j, OK (R j)) (j : ℕ) (u : Tag) :
    ‖tag P R j u‖ ≤ 1 := by
  rw [tag,norm_mul,norm_mul,norm_mul,play_unit hp,play_unit hr,one_mul,one_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (level_le hr ..)).trans (level_le hp ..)

lemma tag_neutral (P R : ℕ → Note) (j : ℕ) : tag P R j Tag.neutral = 1 := by
  simp [tag,play,Tag.neutral,Chord.nil,level,Amp.nil]

end
end Linnik2.Finch.Metre

end

/- MetreTune -/
section
namespace Linnik2.Finch.Metre
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {P R : ℕ → Note} {j k M X h : ℕ}

def key (j : ℕ) (x y : ZMod N) (u : Tag) :=
  (y * (u.y:ZMod N) + (x-y) * (u.z:ZMod N)) * (2:ZMod N)^(j+1)

def tune (P R : ℕ → Note) (j : ℕ) (x y : ZMod N) (u : Tag) :=
  tag P R j u * stdAddChar (key j x y u)

lemma tune_exact (hp : ∀ j, OK (P j)) (hr : ∀ j, OK (R j)) (j : ℕ)
    (x y : ZMod N) : Exact (tune P R j x y) := by
  intro u v
  have he : key j x y (u.minus v) = key j x y u + -key j x y v := by
    simp only [key,Tag.minus,Int.cast_sub]
    ring
  rw [tune,he,AddChar.map_add_eq_mul,char_neg]
  simp only [tune,tag,Tag.minus,play_minus hp,play_minus hr,map_mul,level_add,Complex.ofReal_mul,Complex.conj_ofReal]
  ring

lemma tune_layer (hp : ∀ j, OK (P j)) (hr : ∀ j, OK (R j)) (j : ℕ) :
    Layer (tune (N:=N) P R j) := by
  refine ⟨tune_exact hp hr j,?_,?_,?_,?_⟩
  · intro x y u
    simpa [tune,stdAddChar_apply] using tag_unit hp hr j u
  · intro x y u hu
    simp only [tune,key,hu]
    congr 2
    ring
  · intro x y u hu
    simp [tune,key,hu]
  refine ⟨fun u => (u.z:ZMod N) * 2^(j+1),?_⟩
  intro x y u hu
  simp [tune,key,hu,mul_assoc]

lemma tune_neg (hp : ∀ j, OK (P j)) (hr : ∀ j, OK (R j)) (j : ℕ)
    (x y : ZMod N) (u : Tag) : tune P R j x y u.neg = conj (tune P R j x y u) := by
  have he : key j x y u.neg = -key j x y u := by
    simp only [key,Tag.neg,Int.cast_neg]
    ring
  rw [tune,he,char_neg]
  simp only [tune,tag,Tag.neg,play_neg hp,play_neg hr,map_mul,Complex.conj_ofReal]

end
end Linnik2.Finch.Metre

end

/- MetreRepeat -/
section
namespace Linnik2.Finch.Metre
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {P R : ℕ → Note} {j k M X h : ℕ}
open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}

def repeatAt (p : Fin D → Note) (k : ℕ) := p ⟨k % D,Nat.mod_lt _ (NeZero.pos _)⟩

lemma repeat_unit (hp : ∀ j, OK (p j)) (k : ℕ) : OK (repeatAt p k) := hp _

lemma repeat_shift (p : Fin D → Note) (i : Fin D) (k j : ℕ) :
    repeatAt p (i.val+D*k+j) = repeatAt p (i.val+j) := by
  rw [Nat.add_right_comm]
  simp [repeatAt,Nat.add_mul_mod_self_left]

lemma repeat_tag (p q' : Fin D → Note) (i : Fin D) (k : ℕ) (u : Tag) :
    tag (repeatAt p) (repeatAt q') (i.val+D*k) u =
    tag (repeatAt p) (repeatAt q') i.val u := by
  have h (p : Fin D → Note) : repeatAt p (i.val+D*k) = repeatAt p i.val := repeat_shift p i k 0
  simp only [tag,play,level,repeat_shift,h]

lemma split_sum (D M : ℕ) (f : ℕ → ℂ) :
    (𝔼 j : Fin (M*D), f j.val) = 𝔼 i : Fin D, 𝔼 j : Fin M, f (i.val+D*j.val) := by
  have hs : (∑ j : Fin (M*D), f j.val) = ∑ i : Fin D, ∑ j : Fin M, f (i.val+D*j.val) := by
    rw [sum_comm,←Fintype.sum_prod_type']
    exact (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm
  simp only [expect_eq_sum_div_card,card_univ,Fintype.card_fin,hs,←sum_div,div_div,Nat.cast_mul]

omit [NeZero D] in
lemma pos_equiv (a : ℕ) (i : Fin D) (x : ZMod N) :
    (𝔼 j : Fin (span D N), stdAddChar (x*(a:ZMod N)*2^(i.val+D*j.val+1))) =
      conj (symb (ray N D (a*2^i.val)) x) := by
  simp only [symb,expect_eq_sum_div_card,card_univ,map_div₀,map_sum,map_natCast,
    char_neg,starRingEnd_self_apply]
  refine congrArg (fun z : ℂ => z / (Fintype.card (Fin (span D N)) : ℂ)) ?_
  refine sum_congr rfl fun j _ => ?_
  simp only [ray,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_one]
  refine congrArg (fun v : ZMod N => stdAddChar v) ?_
  ring

end
end Linnik2.Finch.Metre

end

/- MetreUnit -/
section
namespace Linnik2.Finch.Metre
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {P R : ℕ → Note} {j k M X h : ℕ}

lemma pure_seal (hp : ∀ j, OK (P j)) (hr : ∀ j, OK (R j)) (j : ℕ) (u : Tag) :
    Seal S T (fun x y => tune P R j x y u) 1 := by
  let f (x : ZMod N) := tag P R j u * stdAddChar (x * (u.z:ZMod N) * 2^(j+1))
  let g (y : ZMod N) := stdAddChar (y * ((u.y:ZMod N) - (u.z:ZMod N)) * 2^(j+1))
  have hs := Oar.scalar (S:=S) (T:=T) f g zero_le_one zero_le_one
    (by simp [f,stdAddChar_apply,tag_unit hp hr]) (by simp [g,stdAddChar_apply])
  rw [mul_one] at hs
  convert hs using 1
  funext x y
  rw [tune]
  unfold f g
  rw [mul_assoc,← AddChar.map_add_eq_mul]
  congr 2
  unfold key
  ring

lemma real_seal (hp : ∀ j, OK (P j)) (hr : ∀ j, OK (R j)) (j : ℕ) (u : Tag) :
    Seal S T (takeC (meter (tune P R j) u)) 1 := by
  have h := ((pure_seal (S:=S) (T:=T) hp hr j u).add
    (pure_seal hp hr j u.neg)).scale ((2:ℂ)⁻¹)
  rw [norm_inv,Complex.norm_ofNat,show (2:ℝ)⁻¹*(1+1)=1 by norm_num] at h
  convert h using 1
  funext x y
  simp only [takeC,meter,Pi.smul_apply,Pi.add_apply,tune_neg hp hr,smul_eq_mul,Complex.re_eq_add_conj]
  ring

lemma average [Nonempty I] (f : I → ZMod N → ZMod N → ℂ) (h : ∀ i, Seal S T (f i) r) :
    Seal S T (fun x y => 𝔼 i, f i x y) r := by
  have hs := seal_sum univ f (fun _ => r) (fun i _ => h i)
  have hc := hs.scale (Fintype.card I:ℂ)⁻¹
  rw [norm_inv,Complex.norm_natCast,sum_const,card_univ,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity)] at hc
  convert hc using 1
  funext x y
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,expect_eq_sum_div_card,card_univ,
    div_eq_inv_mul]

end
end Linnik2.Finch.Metre

end

/- OreGate -/
section
namespace Linnik2.Finch.Ore
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {F : Measure N}

def need (l : Poly) := (l.map fun u => u.1.y.natAbs).sum
def budget (l : Poly) := (l.map fun u => |(u.2:ℝ)|).sum

structure Gate (S T : Set (ZMod N)) (F : Measure N) (m : ℕ) (δ : ℝ) : Prop where
  nn : 0 ≤ δ
  bound : ∀ u, Seal S T (takeC (F u)) 1
  one : ∀ x y, F Tag.neutral x y = 1
  neg : ∀ u : Tag, F u.neg = F u
  small : ∀ u : Tag, u.hush → u.y.natAbs ≤ m → Seal S T (takeC (F u)) δ
  step : ∀ u : Tag, u.ready → Seal S T (takeC (F u)-takeC (F u.half)) δ

lemma Gate.roll (h : Gate S T F m δ) (u : Tag) (n : ℕ) :
    Seal S T (takeC (F u)-takeC (F (u.roll n))) (n*δ) := by
  induction n generalizing u with
  | zero =>
    rw [Tag.roll,sub_self,Nat.cast_zero,zero_mul]
    exact Finch.zero ..
  | succ n ih =>
    rw [Tag.roll,Nat.cast_succ,add_mul,one_mul,add_comm]
    have hs : Seal S T (takeC (F u)-takeC (F u.step)) δ := by
      rw [Tag.step]
      split
      · exact h.step u ‹_›
      rw [sub_self]
      exact (Finch.zero ..).le h.nn
    simpa only [sub_add_sub_cancel] using hs.add (ih u.step)

lemma Gate.face (h : Gate S T F m δ) (u : Tag) : F u.face = F u := by
  rw [Tag.face]
  split
  · exact h.neg u
  rfl

lemma Gate.single (h : Gate S T F m δ) (u : Tag × ℤ) (hu : u.1.y.natAbs ≤ m) :
    Seal S T ((u.2:ℂ) • takeC (F u.1) - ((fixed u).2:ℂ) • takeC (F (fixed u).1))
      (|(u.2:ℝ)| *(4*δ)) := by
  have hn : ‖(u.2:ℂ)‖ = |(u.2:ℝ)| := by
    rw [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  rw [fixed]
  split
  · next hx =>
    have hs := ((h.small u.1 hx hu).le (by linarith [h.nn] : δ ≤ 4*δ)).scale (u.2:ℂ)
    rw [hn] at hs
    simpa using hs
  change Seal S T ((u.2:ℂ) • takeC (F u.1) - (u.2:ℂ) • takeC (F u.1.canon)) _
  rw [Tag.canon,h.face,←smul_sub]
  simpa only [Nat.cast_ofNat,hn] using (h.roll u.1 4).scale (u.2:ℂ)

end
end Linnik2.Finch.Ore

end

/- OreDue -/
section
namespace Linnik2.Finch.Ore
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {F : Measure N}

lemma Gate.errors (h : Gate S T F m δ) (l : Poly) (hl : need l ≤ m) :
    Seal S T (pay F l - pay F (l.map fixed)) (budget l * (4*δ)) := by
  induction l with
  | nil =>
    rw [List.map_nil,sub_self]
    simpa [budget] using Finch.zero S T
  | cons u l ih =>
    rw [show need (u::l) = u.1.y.natAbs + need l by simp [need] ] at hl
    rw [List.map_cons,pay_cons,pay_cons,add_sub_add_comm,
      show budget (u::l) = |(u.2:ℝ)| + budget l by simp [budget],add_mul]
    exact (h.single u (by omega)).add (ih (by omega))

lemma Gate.price (h : Gate S T F m δ) (l : Poly) (hl : need l ≤ m) :
    Mark S T (pay F l) ((total l:ℝ)+budget l*(4*δ)) (2*(tolls (canon l)+0)) := by
  have he : pay F (canon l) = pay F (l.map fixed) := by
    funext x y
    simp only [pay,cash_canon]
  have h₀ := good (canon l) h.bound h.one
  rw [he] at h₀
  have hs := h₀.add (Mark.base (h.errors l hl))
  rw [add_sub_cancel] at hs
  exact hs

def mix (f : I → Measure N) : Measure N := fun u x y => 𝔼 i, f i u x y

omit [NeZero N] in
lemma pay_mix (f : I → Measure N) (l : Poly) (x y : ZMod N) :
    pay (mix f) l x y = 𝔼 i, pay (f i) l x y := by
  induction l with
  | nil => simp [pay,cash_nil]
  | cons u l ih =>
    simp only [pay_cons,Pi.add_apply,Pi.smul_apply,smul_eq_mul,expect_add_distrib,←mul_expect,ih]
    simp only [takeC,mix,expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
      Complex.ofReal_natCast]

lemma Valid.mix {l : Poly} (hl : Valid l r) :
    ∃ a : ℝ, ∀ {I : Type} [Fintype I] [Nonempty I] {N : ℕ} [NeZero N] (S T : Set (ZMod N))
      (H : I → ZMod N → ZMod N → Tag → ℂ), (∀ i, Layer (H i)) →
      Mark S T (-pay (Ore.mix (fun i => meter (H i))) l) r a := by
  obtain ⟨a,ha⟩ := hl
  refine ⟨a,?_⟩
  intro I _ _ N _ S T H h
  have hh := Mark.mean (f:=fun i => -pay (meter (H i)) l) (g:=fun _ => r)
    (fun i => ha S T (h i))
  rw [expect_const univ_nonempty] at hh
  convert hh using 1
  funext x y
  simp only [pay_mix,Pi.neg_apply,expect_neg_distrib]

end
end Linnik2.Finch.Ore

end

/- OreQuote -/
section
namespace Linnik2.Finch.Ore
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {F : Measure N}

def offer (F : Measure N) (x y : ZMod N) : ℂ := Complex.ofReal ((5*F Tag.py x y + 4*F Tag.py1 x y - 2*F Tag.py2 x y) +
    (5*F Tag.qz x y + 4*F Tag.qz1 x y - 2*F Tag.qz2 x y))

def Quote (r : ℝ) :=
  ∃ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ a : ℝ, ∀ {I : Type} [Fintype I] [Nonempty I]
    {N : ℕ} [NeZero N] (S T : Set (ZMod N)) (H : I → ZMod N → ZMod N → Tag → ℂ),
    (∀ i, Layer (H i)) → Gate S T (mix (fun i => meter (H i))) m δ →
    Mark S T (offer (mix (fun i => meter (H i)))) r a

omit [NeZero N] in
lemma offer_eq (F : Measure N) {k : ℤ} (hk : 0 < (k:ℝ)) :
    (((k:ℝ)⁻¹:ℝ):ℂ) • pay F (target k) = offer F := by
  funext x y
  simp only [offer,pay,target,cash_cons,cash_nil,add_zero,Pi.smul_apply,smul_eq_mul,
    ← Complex.ofReal_mul,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
  congr 1
  field_simp
  ring

lemma allowance (b : ℝ) (h : s < r) :
    ∃ δ : ℝ, 0 < δ ∧ s+b*(4*δ) ≤ r := by
  have hh : Tendsto (fun x : ℝ => s+b*(4*x)) (𝓝 0) (𝓝 s) := by
    simpa using (show Continuous (fun x : ℝ => s+b*(4*x)) by fun_prop).continuousAt
      (x:=0) |>.tendsto
  have hx : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  exact (hx.and
    ((hh.eventually (ge_mem_nhds h)).filter_mono nhdsWithin_le_nhds)).exists

theorem quote_ok {D : Data} (hc : D.check = true) {k : ℤ} (hk : 0 < (k:ℝ))
    (h : (charge D k:ℝ) < k*r) : Quote r := by
  let l := target k ++ D.poly
  obtain ⟨δ,hδ,hg⟩ := allowance (budget l) h
  obtain ⟨a,ha⟩ := (checked hc).mix
  let w := (k:ℝ)⁻¹
  refine ⟨need l,δ,hδ,(w+w^2)*(2*(a+2*(tolls (canon l)+0))),?_⟩
  intro I _ _ N _ S T H hH hG
  have hm := (ha S T H hH).add (hG.price l le_rfl)
  unfold l at hm
  rw [pay_add,add_comm (pay _ (target _)),neg_add_cancel_left] at hm
  have hu := hm.scale (inv_nonneg.mpr hk.le)
  rw [offer_eq _ hk] at hu
  refine hu.relax ?_ le_rfl
  rw [inv_mul_le_iff₀ hk]
  rw [charge,Int.cast_add,add_assoc] at hg
  exact hg

end
end Linnik2.Finch.Ore

end

/- MetreTurn -/
section
namespace Linnik2.Finch.Metre
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {P R : ℕ → Note} {j k M X h : ℕ}

lemma tune_half (P R : ℕ → Note) (j : ℕ) (x y : ZMod N) {u : Tag} (hu : u.ready) :
    tune P R j x y u = tune P R (j+1) x y u.half := by
  have h₁ : (u.y:ZMod N) = 2 * ↑(u.y / 2) := by
    rw [←Int.cast_ofNat,←Int.cast_mul,Int.mul_ediv_cancel' hu.1]
  have h₂ : (u.z:ZMod N) = 2 * ↑(u.z / 2) := by
    rw [←Int.cast_ofNat,←Int.cast_mul,Int.mul_ediv_cancel' hu.2.1]
  rw [tune,tune,tag,tag,play_tail P j hu.2.2.1,play_tail R j hu.2.2.2.1,
    level_tail P j hu.2.2.2.2.1,level_tail R j hu.2.2.2.2.2]
  congr 2
  rw [key,key,h₁,h₂,pow_succ _ (j+1)]
  simp only [Tag.half]
  ring

def scan (N M : ℕ) [NeZero N] (P R : ℕ → Note) :=
  Ore.mix (fun j : Fin M => meter (tune (N:=N) P R j))

lemma scan_sum (M : ℕ) (P R : ℕ → Note) (u : Tag) (x y : ZMod N) :
    takeC (scan N M P R u) x y = 𝔼 j : Fin M,
      takeC (meter (tune P R j) u) x y := by
  simp only [takeC,scan,Ore.mix,expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast]

lemma turn (hp : ∀ j, OK (P j)) (hr : ∀ j, OK (R j)) (M : ℕ)
    {u : Tag} (hu : u.ready) :
    Seal S T (takeC (scan N M P R u)-takeC (scan N M P R u.half)) (2/M) := by
  let K (j : ℕ) := takeC (meter (tune (N:=N) P R j) u.half)
  have he : takeC (scan N M P R u)-takeC (scan N M P R u.half) =
      (M:ℂ)⁻¹ • (K M + (-1:ℂ) • K 0) := by
    funext x y
    have hf := Crag.run_diff M (fun j => K j x y) 0
    simp only [Crag.run,zero_add,add_comm 1 _,div_eq_inv_mul] at hf
    simp only [Pi.sub_apply,scan_sum]
    simp only [takeC,meter,tune_half P R _ _ _ hu,Pi.smul_apply,
      Pi.add_apply,smul_eq_mul,neg_one_mul,←sub_eq_add_neg]
    exact hf
  rw [he]
  have hs := ((real_seal (S:=S) (T:=T) hp hr M u.half).add
    ((real_seal hp hr 0 u.half).scale (-1:ℂ))).scale (M:ℂ)⁻¹
  rw [norm_inv,Complex.norm_natCast,norm_neg,norm_one,one_mul,one_add_one_eq_two,
    ←div_eq_inv_mul] at hs
  exact hs

end
end Linnik2.Finch.Metre

end

/- MetreSigned -/
section
namespace Linnik2.Finch.Metre
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {P R : ℕ → Note} {j k M X h : ℕ}
open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}

omit [NeZero D] in
lemma signed_equiv (a : ℤ) (i : Fin D) (x : ZMod N) :
    ‖𝔼 j : Fin (span D N), stdAddChar (x*(a:ZMod N)*2^(i.val+D*j.val+1))‖ =
      ‖symb (ray N D (a.natAbs*2^i.val)) x‖ := by
  have ht := congrArg norm (pos_equiv a.natAbs i x)
  rw [RCLike.norm_conj] at ht
  refine Eq.trans ?_ ht
  rcases le_total 0 a with ha|ha
  · have he : (a:ZMod N) = (a.natAbs:ZMod N) := by
      rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg ha]
    rw [he]
  have he : (a:ZMod N) = -(a.natAbs:ZMod N) := by
    rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos ha,Int.cast_neg,neg_neg]
  simp only [he,mul_neg,neg_mul,char_neg,←conj_avg,RCLike.norm_conj]

lemma hush_at (hp : ∀ j, OK (p j)) (hq : ∀ j, OK (q' j)) {u : Tag}
    (hu : u.hush) (hm : u.y.natAbs ≤ m) (x y : ZMod N)
    (hx : Quiet D (m*2^D) δ x) (i : Fin D) :
    ‖𝔼 j : Fin (span D N), tune (repeatAt p) (repeatAt q') (i.val+D*j.val) x y u‖ ≤ δ := by
  have he (j : ℕ) : key j x y u = x * (u.y:ZMod N) * 2^(j+1) := by
    rw [key,←hu.1]
    ring
  simp only [tune,he,repeat_tag,←mul_expect,norm_mul,signed_equiv]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _)
    (tag_unit (repeat_unit hp) (repeat_unit hq) ..))
  refine hx _ (mem_Icc.mpr ⟨?_,Nat.mul_le_mul hm (Nat.pow_le_pow_right (by decide) i.isLt.le)⟩)
  exact Nat.mul_pos (Int.natAbs_pos.mpr hu.2) (by positivity)

end
end Linnik2.Finch.Metre

end
