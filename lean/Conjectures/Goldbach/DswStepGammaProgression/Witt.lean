import Conjectures.Goldbach.DswStepGammaProgression.Amplify

noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Orbit
variable {p : ℕ} [Fact p.Prime] {T U : ℕ → ℤ} {n k d : ℕ}
namespace PeriodicSum

lemma initial_segments (h : ∀ N, ∃ V, PeriodicSum V ∧ ∀ j, 0 < j → j ≤ N → V j = T j) :
    PeriodicSum T := by
  have he (N) : ∃ u : ℕ → ℤ, ∀ i : ℕ, 0 < i → i ≤ N →
      ∑ j ∈ i.divisors, (j:ℤ) * u j = T i := by
    obtain ⟨V,⟨u,hu⟩,hv⟩ := h N
    exact ⟨u,fun i hi hi' => (hu i hi).trans (hv i hi hi')⟩
  choose u hu using he
  have hc (i) (hi : 0 < i) (m n) (hm : i ≤ m) (hn : i ≤ n) : u m i = u n i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have ha := (hu m i hi hm).trans (hu n i hi hn).symm
      have hv : i ∈ i.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,hi.ne'⟩
      have ht : ∑ j ∈ i.divisors.erase i, (j:ℤ)*u m j =
          ∑ j ∈ i.divisors.erase i, (j:ℤ)*u n j := by
        refine sum_congr rfl fun j hj => ?_
        obtain ⟨hj,hj'⟩ := mem_erase.mp hj
        have hd := (Nat.mem_divisors.mp hj').1
        have hl := Nat.le_of_dvd hi hd
        rw [ih j (lt_of_le_of_ne hl hj) (Nat.pos_of_dvd_of_pos hd hi) (hl.trans hm) (hl.trans hn)]
      rw [← add_sum_erase _ _ hv,← add_sum_erase i.divisors (fun j => (j:ℤ)*u n j) hv,ht] at ha
      exact mul_left_cancel₀ (by exact_mod_cast hi.ne' : (i:ℤ) ≠ 0) (add_right_cancel ha)
  refine ⟨fun i => u i i,fun i hi => ?_⟩
  rw [← hu i i hi le_rfl]
  refine sum_congr rfl fun j hj => ?_
  have hd := (Nat.mem_divisors.mp hj).1
  exact congrArg ((j:ℤ)* ·) (hc j (Nat.pos_of_dvd_of_pos hd hi) j i le_rfl (Nat.le_of_dvd hi hd))

def pulse (d j : ℕ) : ℤ := if d ∣ j then d else 0

lemma pulse_ok (d : ℕ) : PeriodicSum (pulse d) := by
  refine ⟨fun j => if j=d then 1 else 0,fun i hi => ?_⟩
  simp [pulse,mul_ite,Finset.sum_ite_eq',Nat.mem_divisors,hi.ne']

lemma pulse_mul (d k : ℕ) : PeriodicSum (fun i => pulse d i * pulse k i) := by
  refine ((pulse_ok (Nat.lcm d k)).mult (Nat.gcd d k)).congr fun i hi => ?_
  simp only [pulse,Nat.lcm_dvd_iff]
  by_cases hd : d ∣ i <;> by_cases hk : k ∣ i <;>
    simp [hd,hk] <;> exact_mod_cast Nat.gcd_mul_lcm d k

lemma expand (h : PeriodicSum T) (N : ℕ) :
    ∃ u : ℕ → ℤ, ∀ i : ℕ, 0 < i → i ≤ N → ∑ j ∈ Icc 1 N,u j * pulse j i = T i := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u,fun i hi hn => ?_⟩
  have he : i.divisors = (Icc 1 N).filter fun j => j ∣ i := by
    ext j
    rw [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun ⟨hd,_⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hi,(Nat.le_of_dvd hi hd).trans hn⟩,hd⟩,
      fun h => ⟨h.2,hi.ne'⟩⟩
  rw [← hu i hi,he,sum_filter]
  simp only [pulse,mul_ite,mul_zero,mul_comm]

lemma prod (h : PeriodicSum T) (g : PeriodicSum U) : PeriodicSum (fun i => T i * U i) := by
  apply initial_segments
  intro N
  obtain ⟨u,hu⟩ := h.expand N
  obtain ⟨v,hv⟩ := g.expand N
  refine ⟨_,PeriodicSum.sum (Icc 1 N) (fun j i =>
    ∑ k ∈ Icc 1 N,(u j*v k)*(pulse j i * pulse k i)) (fun j _ =>
      PeriodicSum.sum _ _ (fun k _ => (pulse_mul j k).mult _)),?_⟩
  intro i hi hN
  rw [← hu i hi hN,← hv i hi hN,sum_mul]
  simp only [mul_sum,mul_mul_mul_comm (u _) (v _)]

lemma raise (h : PeriodicSum T) (k : ℕ) : PeriodicSum (fun i => T i ^ k) := by
  induction k with
  | zero => exact (pulse_ok 1).congr (by intro i _;simp [pulse])
  | succ k ih => exact (ih.prod h).congr fun i _ => (pow_succ _ _).symm

def delay (k : ℕ) (T : ℕ → ℤ) (i : ℕ) := if k ∣ i then (k:ℤ) * T (i/k) else 0

lemma shift (h : PeriodicSum T) (hk : 0 < k) : PeriodicSum (delay k T) := by
  apply initial_segments
  intro N
  obtain ⟨u,hu⟩ := h.expand N
  refine ⟨_,PeriodicSum.sum (Icc 1 N) (fun j i => u j * pulse (k*j) i)
    (fun j _ => (pulse_ok _).mult _),?_⟩
  intro i hi hn
  unfold delay
  split
  · rename_i hd
    rw [← hu _ (Nat.div_pos (Nat.le_of_dvd hi hd) hk) ((Nat.div_le_self _ _).trans hn),mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold pulse
    have he : j ∣ i/k ↔ k*j ∣ i := by rw [Nat.dvd_div_iff_mul_dvd hd]
    by_cases hj : k*j ∣ i <;> simp [he,hj] <;> ring
  rename_i hd
  exact sum_eq_zero fun j _ => by
    rw [pulse,ite_eq_right (fun h => hd (dvd_trans (dvd_mul_right _ _) h)),mul_zero]

lemma integral (h : PeriodicSum T) : IntegralTrace T := by
  obtain ⟨u,hu⟩ := h
  let W (a : ℕ → ℕ) (n : ℕ) : ℤ := ∑ i ∈ n.divisors, (i:ℤ) * a i
  have hw (a) : IntegralTrace (W a) := by
    apply integral_zeta
    refine ⟨a,fun n hn => ?_⟩
    unfold W
    rw [← sum_filter]
    suffices n.divisors = (Icc 1 n).filter (fun i => i ∣ n) from congrArg (fun t : Finset ℕ => ∑ i ∈ t, (i:ℤ)*a i) this
    ext i
    rw [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun ⟨d,_⟩ => ⟨⟨Nat.pos_of_dvd_of_pos d hn,Nat.le_of_dvd hn d⟩,d⟩,fun e => ⟨e.2,by omega⟩⟩
  apply ((hw (fun n => (u n).toNat)).sub (hw (fun n => (-u n).toNat))).congr
  intro n hn
  dsimp only [W]
  rw [← hu n hn,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sub,show ((u i).toNat:ℤ) - ((-u i).toNat:ℤ) = u i by omega]

open Function

lemma by_orbit {X : Type} (F : X → X) (V : ℕ → Finset X)
    (h : ∀ n, 1 ≤ n → ∀ x, x ∈ V n ↔ IsPeriodicPt F n x) (a : ℕ → X → ℤ)
    (hf : ∀ n, 1 ≤ n → ∀ x ∈ V n, ∀ j, a n (F^[j] x) = a n x)
    (hp : ∀ k, 1 ≤ k → ∀ x ∈ V k, PeriodicSum (fun i => a (k*i) x)) :
    PeriodicSum (fun n => ∑ x ∈ V n, a n x) := by
  apply initial_segments
  intro N
  let S := ((Icc 1 N).biUnion V).image (periodicOrbit F)
  have ht (c : Cycle X) (hc : c ∈ S) :
      PeriodicSum (fun n => ∑ x ∈ (V n).filter (fun y => periodicOrbit F y = c), a n x) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    obtain ⟨m,hm,hx⟩ := mem_biUnion.mp hx
    have hper := (h m (mem_Icc.mp hm).1 x).mp hx
    let k := minimalPeriod F x
    have hk : 0 < k := hper.minimalPeriod_pos (mem_Icc.mp hm).1
    have hu := minimalPeriod_pos_iff_mem_periodicPts.mp hk
    have hxx : x ∈ primitiveSet F V k := (primitive_iff F V h hk x).mpr rfl
    apply ((hp k hk x (mem_filter.mp hxx).1).shift hk).congr
    intro n hn
    have hr (y : X) (hy : periodicOrbit F y = periodicOrbit F x) :
        minimalPeriod F y = k := by
      have hd := congrArg Cycle.length hy
      rwa [periodicOrbit_length,periodicOrbit_length] at hd
    let A := (V n).filter (fun y => periodicOrbit F y = periodicOrbit F x)
    have hb : (∑ y ∈ A, a n y) = ∑ _y ∈ A, a n x := by
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      have hy' := (h n hn y).mp hy
      have hy'' := self_mem_periodicOrbit (minimalPeriod_pos_iff_mem_periodicPts.mp
        (hy'.minimalPeriod_pos hn))
      rw [he,mem_periodicOrbit_iff hu] at hy''
      obtain ⟨j,rfl⟩ := hy''
      apply hf n hn x _ j
      rw [h n hn,isPeriodicPt_iff_minimalPeriod_dvd]
      change k ∣ n
      rw [← hr _ he]
      exact hy'.minimalPeriod_dvd
    rw [hb,sum_const,nsmul_eq_mul,delay]
    split
    · rename_i hd
      have he : A = (primitiveSet F V k).filter (fun y => periodicOrbit F y = periodicOrbit F x) := by
        ext y
        rw [mem_filter,mem_filter,h n hn,primitive_iff F V h hk,isPeriodicPt_iff_minimalPeriod_dvd]
        exact ⟨fun H => ⟨hr _ H.2,H.2⟩,fun H => ⟨H.1.symm ▸ hd,H.2⟩⟩
      rw [he,orbit_card F V h hk _ (mem_image_of_mem _ hxx),Nat.mul_div_cancel' hd]
    rename_i hd
    have he : A = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      exact hd ((hr _ he) ▸ ((h n hn y).mp hy).minimalPeriod_dvd)
    rw [he,card_empty,Nat.cast_zero,zero_mul]
  refine ⟨_,PeriodicSum.sum S (fun c n =>
    ∑ x ∈ (V n).filter (fun y => periodicOrbit F y = c), a n x) ht,?_⟩
  intro i hi hn
  exact sum_fiberwise_of_maps_to (fun x hx =>
    mem_image_of_mem _ (mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨hi,hn⟩,hx⟩)) _
