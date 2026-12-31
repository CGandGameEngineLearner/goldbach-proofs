import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

-- This argument adapts our DA07 alternating trail construction, retaining the two edge colors.
-- Weight bounds force every extracted trail to have the same length in the equality case.
open Finset
namespace LayerRoad
abbrev Bag := Finset ℕ
def touch (S : Bag) (u : ℕ) := if u ∈ S then 1 else 0
def bit (u v : ℕ) := if u=v then 1 else 0
def deg (g : ℕ → Bag) (A : Bag) (u : ℕ) := ∑ a ∈ A, touch (g a) u
def reg (g : ℕ → Bag) (A : Bag) := ∀ a ∈ A, (g a).card = 2
def route (g : ℕ → Bag) (A B : Bag) (x k : ℕ) :=
  ∃ v e : ℕ → ℕ,
   (v 0=x ∨ v 0=0) ∧ v (2*k+1)=0 ∧
   (∀ i ∈ Icc 1 (2*k), v i ≠ 0) ∧
   Set.InjOn e (↑(range (2*k+1)) : Set ℕ) ∧
   ∀ i < 2*k+1, e i ∈ (if i % 2=0 then A else B) ∧ v i ≠ v (i+1) ∧ g (e i) = {v i,v (i+1)}
theorem touch_pair {u v : ℕ} (hne : u ≠ v) (r : ℕ) :
    touch {u,v} r = bit r u + bit r v := by
  unfold touch bit
  simp only [mem_insert,mem_singleton]
  split_ifs <;> simp_all
theorem step {g : ℕ → Bag} {A : Bag} (hr : reg g A) {u : ℕ} (hd : 0 < deg g A u) :
    ∃ e ∈ A, ∃ v, v ≠ u ∧ g e = {u,v} ∧
      ∀ r, deg g A r = deg g (A.erase e) r + bit r u + bit r v := by
  obtain ⟨e,he,hu⟩ : ∃ e ∈ A, u ∈ g e := by
    by_contra! h
    have : deg g A u = 0 := sum_eq_zero fun a ha => ite_eq_right (h a ha)
    omega
  obtain ⟨x,y,hxy,hg⟩ := card_eq_two.mp (hr e he)
  obtain ⟨v,hv,eq⟩ : ∃ v, v ≠ u ∧ g e = {u,v} := by
    rw [hg,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact ⟨y,Ne.symm hxy,hg⟩
    · exact ⟨x,hxy,hg.trans (pair_comm _ _)⟩
  refine ⟨e,he,v,hv,eq,fun r => ?_⟩
  unfold deg
  rw [← sum_erase_add _ _ he, eq, touch_pair (Ne.symm hv), Nat.add_assoc]
def join (a b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | i+2 => f i
theorem extendPath {g : ℕ → Bag} {A B : Bag} {x u y e d k : ℕ}
    (hd : Disjoint A B) (ha : e ∈ A) (hb : d ∈ B)
    (hu : u ≠ x) (hu0 : u ≠ 0) (hy : y ≠ u)
    (he : g e = {x,u}) (hf : g d = {u,y})
    (hh : route g (A.erase e) (B.erase d) y k) :
    ∃ j ≤ k+1, route g A B x j := by
  obtain ⟨v,f,hv,hend,hzero,hin,hf'⟩ := hh
  have hs (i : ℕ) : (if i % 2=0 then A.erase e else B.erase d) ⊆ (if i % 2=0 then A else B) := by split <;> exact erase_subset _ _
  by_cases hz : v 0 = 0
  · exact ⟨k, by omega,v,f,Or.inr hz,hend,hzero,hin,fun i hi =>
      ⟨hs i (hf' i hi).1,(hf' i hi).2⟩⟩
  have hv0 := hv.resolve_right hz
  have hed := disjoint_left.mp hd ha
  have ned : e ≠ d := by rintro rfl; contradiction
  have hne (i : ℕ) (hi : i < 2*k+1) : f i ≠ e ∧ f i ≠ d := by
    have hv' := (hf' i hi).1
    have heq : f i ∈ A.erase e ∪ B.erase d := by split at hv' <;> simp [hv']
    simp only [mem_union,mem_erase] at heq
    rcases heq with ⟨ne,h⟩ | ⟨ne,h⟩
    · exact ⟨ne,fun eq => disjoint_left.mp hd h (eq.symm ▸ hb)⟩
    · exact ⟨fun eq => hed (eq ▸ h),ne⟩
  refine ⟨k+1, le_rfl,join x u v,join e d f,Or.inl rfl,?_,?_,?_,?_⟩
  · rw [show 2*(k+1)+1=2*k+1+2 by omega]
    exact hend
  · intro i hi
    replace hi := mem_Icc.mp hi
    match i with
    | 0 => omega
    | 1 => exact hu0
    | i+2 =>
      by_cases hi0 : i=0
      · subst i; exact hz
      exact hzero i (mem_Icc.mpr (by omega))
  · intro i hi j hj hij
    simp only [mem_coe,mem_range] at hi hj
    match i,j with
    | 0,0 | 1,1 => rfl
    | 0,1 => exact False.elim (ned hij)
    | 1,0 => exact False.elim (ned hij.symm)
    | i+2,0 => exact False.elim ((hne i (by omega)).1 hij)
    | i+2,1 => exact False.elim ((hne i (by omega)).2 hij)
    | 0,j+2 => exact False.elim ((hne j (by omega)).1 hij.symm)
    | 1,j+2 => exact False.elim ((hne j (by omega)).2 hij.symm)
    | i+2,j+2 =>
      have hk : i=j := hin (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) hij
      omega
  · intro i hi
    match i with
    | 0 => exact ⟨ha,Ne.symm hu,he⟩
    | 1 =>
      change d ∈ B ∧ u ≠ v 0 ∧ g d = {u,v 0}
      rw [hv0]
      exact ⟨hb,Ne.symm hy,hf⟩
    | i+2 =>
      obtain ⟨ha',hz',he'⟩ := hf' i (by omega)
      refine ⟨?_,hz',he'⟩
      simpa only [Nat.add_mod_right,join] using hs i ha'
theorem build {g : ℕ → Bag} {A B : Bag} (ha : reg g A) (hb : reg g B) (hd : Disjoint A B)
    {x m : ℕ} (hm : 0 < m)
    (eq : ∀ r, deg g A r = deg g B r + bit r x + (if r=0 then m else 0)) :
    ∃ k, k+1 ≤ A.card ∧ route g A B x k := by
  have hx : 0 < deg g A x := by rw [eq]; simp [bit]
  obtain ⟨e,he,u,hu,hg,heq⟩ := step ha hx
  have card := card_pos.mpr (show A.Nonempty from ⟨e,he⟩)
  by_cases hu0 : u = 0
  · subst u
    refine ⟨0,card,(fun i => if i=0 then x else 0),fun _ => e,Or.inl rfl,rfl,?_,?_,?_⟩
    · intro i hi; replace hi := mem_Icc.mp hi; omega
    · intro i hi j hj _
      simp only [mem_coe,mem_range] at hi hj
      omega
    · intro i hi
      have : i=0 := by omega
      subst i
      exact ⟨he,Ne.symm hu,hg⟩
  have hv : 0 < deg g B u := by
    have h := heq u
    rw [eq] at h
    rw [show bit u x = 0 by simp [bit,hu], show bit u u = 1 by simp [bit], ite_eq_right hu0] at h
    omega
  obtain ⟨d,hf,y,hy,hg',hde⟩ := step hb hv
  have newEq (r : ℕ) : deg g (A.erase e) r =
      deg g (B.erase d) r + bit r y + (if r=0 then m else 0) := by
    have h := eq r
    rw [heq,hde] at h
    omega
  obtain ⟨k,hk,hr⟩ := build
    (A := A.erase e) (B := B.erase d) (g := g)
    (fun _ h => ha _ (mem_erase.mp h).2) (fun _ h => hb _ (mem_erase.mp h).2)
    (hd.mono (erase_subset _ _) (erase_subset _ _)) hm newEq
  obtain ⟨j,hj,hj'⟩ := extendPath hd he hf hu hu0 hy hg hg' hr
  rw [card_erase_of_mem he] at hk
  exact ⟨j,by omega,hj'⟩
termination_by A.card
decreasing_by rw [card_erase_of_mem he]; omega

theorem total {g : ℕ → Bag} {A : Bag} {D : ℕ} (hr : reg g A) (hs : ∀ x ∈ A, g x ⊆ range (D+1)) :
    deg g A 0 + ∑ i ∈ range D, deg g A (i+1) = 2*A.card := by
  rw [add_comm, ← sum_range_succ' (deg g A) D]
  unfold deg
  rw [sum_comm]
  have h : ∀ a ∈ A, ∑ r ∈ range (D+1), touch (g a) r = 2 := by
    intro a ha
    unfold touch
    have e : (range (D+1)).filter (· ∈ g a) = g a := by
      ext i
      exact mem_filter.trans ⟨And.right, fun hi => ⟨hs a ha hi,hi⟩⟩
    rw [← sum_filter,e,sum_const,hr a ha]
    rfl
  rw [sum_congr rfl h,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]

theorem balance {g : ℕ → Bag} {A B : Bag} {D : ℕ}
    (hr : reg g A) (hs : ∀ x ∈ A, g x ⊆ range (D+1))
    (hr' : reg g B) (hs' : ∀ x ∈ B, g x ⊆ range (D+1))
    (hd : Disjoint A B) (hc : B.card < A.card)
    (heq : ∀ r, r ≠ 0 → deg g A r = deg g B r) :
    ∃ k, k+1 ≤ A.card ∧ route g A B 0 k := by
  have h1 := total hr hs
  have h2 := total hr' hs'
  rw [sum_congr rfl (fun i (_ : i ∈ range D) => heq (i+1) (by omega))] at h1
  apply build hr hr' hd (m:=deg g A 0-deg g B 0-1) (by omega)
  intro r
  by_cases hz : r=0
  · subst r; simp [bit]; omega
  simp [bit,hz,heq r hz]
theorem pull {g : ℕ → Bag} {A B : Bag} {k : ℕ} (hr : route g A B 0 k) :
    ∃ S T : Bag, S ⊆ A ∧ T ⊆ B ∧ S.card = k+1 ∧ T.card = k ∧
      route g S T 0 k ∧ ∀ r, r ≠ 0 → deg g S r = deg g T r := by
  obtain ⟨v,e,h0,hk,mid,hin,he⟩ := hr
  have hv : v 0=0 := h0.elim id id
  have hin0 : Set.InjOn (fun i => e (2*i)) ↑(range (k+1)) := by
    intro i hi j hj hij
    replace hi := mem_range.mp hi
    replace hj := mem_range.mp hj
    have h : 2*i=2*j := hin (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) hij
    omega
  have hin1 : Set.InjOn (fun i => e (2*i+1)) ↑(range k) := by
    intro i hi j hj hij
    replace hi := mem_range.mp hi
    replace hj := mem_range.mp hj
    have h : 2*i+1=2*j+1 := hin (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) hij
    omega
  refine ⟨(range (k+1)).image (fun i => e (2*i)), (range k).image (fun i => e (2*i+1)),
      image_subset_iff.mpr (fun i hi => by simpa using (he (2*i) (by replace hi := mem_range.mp hi; omega)).1),
      image_subset_iff.mpr (fun i hi => by simpa using (he (2*i+1) (by replace hi := mem_range.mp hi; omega)).1),
      (card_image_of_injOn hin0).trans (card_range _), (card_image_of_injOn hin1).trans (card_range _), ?_, ?_⟩
  · refine ⟨v,e,h0,hk,mid,hin,?_⟩
    intro i hi
    refine ⟨?_,(he i hi).2⟩
    split
    · exact mem_image.mpr ⟨i/2, mem_range.mpr (by omega),congrArg e (show 2*(i/2)=i by omega)⟩
    · exact mem_image.mpr ⟨i/2, mem_range.mpr (by omega),congrArg e (show 2*(i/2)+1=i by omega)⟩
  intro r hr
  have htt (i : ℕ) (hi : i < 2*k+1) :
      touch (g (e i)) r = bit r (v i) + bit r (v (i+1)) := by
    rw [(he i hi).2.2,touch_pair (he i hi).2.1]
  unfold deg
  rw [sum_image hin0,sum_image hin1]
  rw [sum_congr rfl (fun i (hi : i ∈ range (k+1)) => htt (2*i) (by replace hi := mem_range.mp hi; omega)),
    sum_congr rfl (fun i (hi : i ∈ range k) => htt (2*i+1) (by replace hi := mem_range.mp hi; omega)),
    sum_add_distrib,sum_add_distrib, sum_range_succ' (fun i => bit r (v (2*i))),
    sum_range_succ (fun i => bit r (v (2*i+1))),hv,hk]
  have hzero : bit r 0=0 := ite_eq_right hr
  simp only [hzero,add_zero,Nat.mul_succ,show ∀ i : ℕ, i+1+1=i+2 by intro;omega]
  exact Nat.add_comm _ _
end LayerRoad

namespace LayerRoad
noncomputable def rise (X : ℕ) (d : ℝ) (v : ℕ → ℕ) (i : ℕ) :=
  if i % 2=0 then (2:ℝ)^(i/2)*v i/d else 2^(i/2)*((X:ℝ)/d)/v i
theorem rising {X i : ℕ} {d : ℝ} (hd : 0 < d) (v : ℕ → ℕ) (h0 : 0 < v i) (h1 : 0 < v (i+1))
    (hlo : X ≤ 2*(v i*v (i+1))) (hhi : v i*v (i+1) < X) :
    rise X d v i ≤ rise X d v (i+1) := by
  have p0 : (0:ℝ) < v i := by exact_mod_cast h0
  have p1 : (0:ℝ) < v (i+1) := by exact_mod_cast h1
  unfold rise
  by_cases h : i % 2=0
  · rw [ite_eq_left h, ite_eq_right (show (i+1) % 2 ≠ 0 by omega), show (i+1)/2=i/2 by omega]
    field_simp
    exact_mod_cast hhi.le
  · rw [ite_eq_right h, ite_eq_left (show (i+1) % 2=0 by omega), show (i+1)/2=i/2+1 by omega,pow_succ]
    field_simp
    have hx : (X:ℝ) ≤ 2*((v i:ℝ)*v (i+1)) := by exact_mod_cast hlo
    nlinarith
theorem geometry {K k X D : ℕ} (v : ℕ → ℕ) (hk : 1 ≤ K) (hx : 0 < X)
    (hd : 2^(K-1)*X ≤ D^2) (h0 : D < v 0) (h1 : D < v (2*k+1))
    (hp : ∀ i ≤ 2*k+1, (v i).Prime)
    (he : ∀ i < 2*k+1, X ≤ 2*(v i*v (i+1)) ∧ v i*v (i+1) < X) :
    let d := Real.sqrt ((2:ℝ)^(K-1)*X)
    let h := fun i => Real.log (rise X d v i)
    K ≤ k ∧ (k=K → (∀ i ≤ 2*k+1, h i ∈ Set.Icc 0 (Real.log 2)) ∧
                         ∀ i < 2*k+1, h i ≤ h (i+1)) := by
  intro d h
  have hd0 : 0 < d := by unfold d; positivity
  have dd : d^2 = (2:ℝ)^(K-1)*X := Real.sq_sqrt (by positivity)
  have hl : d ≤ D := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hd⟩
  have ht : 1 < rise X d v 0 := by
    simp only [rise,Nat.zero_mod,ite_true,Nat.zero_div,pow_zero,one_mul]
    exact (one_lt_div hd0).mpr (hl.trans_lt (by exact_mod_cast h0))
  have inc (i : ℕ) (hi : i < 2*k+1) : rise X d v i ≤ rise X d v (i+1) :=
    rising hd0 v (hp i hi.le).pos (hp _ hi).pos (he i hi).1 (he i hi).2
  have le (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 2*k+1) : rise X d v i ≤ rise X d v j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (inc j hj)
  have finalL : rise X d v (2*k+1) < 2^k*(X:ℝ)/(d^2) := by
    unfold rise
    rw [ite_eq_right (show (2*k+1) % 2 ≠ 0 by omega),show (2*k+1)/2=k by omega]
    have hv : d < v (2*k+1) := hl.trans_lt (by exact_mod_cast h1)
    have hv' := hd0.trans hv
    field_simp
    exact hv
  constructor
  · have t := (ht.trans_le (le 0 _ (by omega) le_rfl)).trans finalL
    rw [one_lt_div (by positivity),dd] at t
    by_contra! hh
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : k ≤ K-1)) (by positivity))) t
  intro hK
  have fg : rise X d v (2*k+1) < 2 := by
    apply finalL.trans_le
    rw [div_le_iff₀ (by positivity),dd,show k=K-1+1 by omega,pow_succ']
    exact le_of_eq (mul_assoc _ _ _)
  constructor
  · intro i hi
    have hy := ht.trans_le (le 0 i (by omega) hi)
    exact ⟨Real.log_nonneg hy.le,Real.log_le_log (by linarith) ((le i _ hi le_rfl).trans fg.le)⟩
  · intro i hi
    exact Real.log_le_log (zero_lt_one.trans (ht.trans_le (le 0 i (by omega) hi.le))) (inc i hi)
end LayerRoad

open Finset
namespace LayerRoad

def vis (D x : ℕ) := (Icc 2 D).filter fun r => Nat.Prime r ∧ r ∣ x
def ends (D x : ℕ) := if (vis D x).card=1 then insert 0 (vis D x) else vis D x
theorem model {X D x : ℕ} (hd : X ≤ D^2) (hx : D < x) (hx' : 1 < x)
    (h : x < X) (hfac : x < x.minFac^3) (he : ¬Nat.Prime x) :
    (ends D x).card=2 ∧ ends D x ⊆ range (D+1) ∧
    ∀ r, r ≠ 0 → (r ∈ ends D x ↔ 2 ≤ r ∧ r ≤ D ∧ r ∣ x) := by
  obtain ⟨q,hq⟩ := Nat.minFac_dvd x
  let p := x.minFac
  change x = p*q at hq
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hqp : q.Prime := by
    have hq1 : q ≠ 1 := by
      intro eq
      rw [eq,mul_one] at hq
      rw [hq] at he; exact he hp
    have hqpos : 0 < q := Nat.pos_of_ne_zero (by intro eq; rw [eq,mul_zero] at hq; omega)
    by_contra hn
    have hle : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hq1).two_le
      ((Nat.minFac_dvd q).trans (by rw [hq]; exact Nat.dvd_mul_left q p : q ∣ x))
    have hsq' := (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self hqpos hn)
    apply (not_le_of_gt hfac)
    change p^3 ≤ x
    calc
      _ = p * p^2 := pow_succ' p 2
      _ ≤ p*q := Nat.mul_le_mul_left p hsq'
      _ = x := hq.symm
  have hpD : p ≤ D := by
    have hh : p^2 ≤ x := Nat.minFac_sq_le_self (by omega) he
    by_contra! hh'
    have := Nat.pow_lt_pow_left hh' (by decide : 2 ≠ 0)
    omega
  have hprime (r : ℕ) (hr : 2 ≤ r) (hu : r ≤ D) (hdv : r ∣ x) : Nat.Prime r := by
    obtain ⟨s,hxq⟩ := hdv
    have hf : p ∣ r*s := hxq ▸ (show p ∣ x from Nat.minFac_dvd _)
    rcases hp.dvd_mul.mp hf with hpr | hps
    · obtain ⟨u,hu'⟩ := hpr
      rw [hu',mul_assoc,hq] at hxq
      have hsu := Nat.eq_of_mul_eq_mul_left hp.pos hxq
      rcases (Nat.dvd_prime hqp).mp (show u ∣ q from ⟨s,hsu⟩) with ho|ho
      · simpa [hu',ho] using hp
      · rw [ho] at hu'; omega
    · obtain ⟨u,hu'⟩ := hps
      rw [hu',mul_left_comm,hq] at hxq
      have hsu := Nat.eq_of_mul_eq_mul_left hp.pos hxq
      rcases (Nat.dvd_prime hqp).mp (show r ∣ q from ⟨u,hsu⟩) with ho|ho
      · omega
      · exact ho.symm ▸ hqp
  have hlo : p ∈ vis D x := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hp.two_le,hpD⟩,hp,Nat.minFac_dvd x⟩
  have his : vis D x ⊆ {p,q} := by
    intro r hr
    obtain ⟨_,hr,hrd⟩ := mem_filter.mp hr
    rw [hq,hr.dvd_mul,Nat.prime_dvd_prime_iff_eq hr hp,Nat.prime_dvd_prime_iff_eq hr hqp] at hrd
    exact mem_insert.mpr (hrd.imp_right mem_singleton.mpr)
  have hhi := card_le_card his
  have htwo : ({p,q}:Bag).card ≤ 2 := by
    simpa using card_insert_le p ({q}:Bag)
  have hlo' := card_pos.mpr (show (vis D x).Nonempty from ⟨p,hlo⟩)
  have hz : 0 ∉ vis D x := by simp [vis]
  constructor
  · unfold ends
    split
    · rw [card_insert_of_notMem hz];omega
    · omega
  have iffV (r : ℕ) (hr : r ≠ 0) : r ∈ ends D x ↔ 2 ≤ r ∧ r ≤ D ∧ r ∣ x := by
    have hit : r ∈ ends D x ↔ r ∈ vis D x := by unfold ends; split <;> simp [hr]
    rw [hit,vis,mem_filter,mem_Icc]
    exact ⟨fun h' => ⟨h'.1.1,h'.1.2,h'.2.2⟩,
      fun h' => ⟨⟨h'.1,h'.2.1⟩,hprime r h'.1 h'.2.1 h'.2.2,h'.2.2⟩⟩
  refine ⟨?_,iffV⟩
  intro r hr
  by_cases hz' : r=0
  · subst r; simp
  exact mem_range.mpr (Nat.lt_succ_of_le ((iffV r hz').mp hr).2.1)

def clip (D p : ℕ) := if p ≤ D then p else 0
theorem factors {X D x : ℕ} (hd : X ≤ D^2) (hx' : 1 < x)
    (h : x < X) (hfac : x < x.minFac^3) (he : ¬Nat.Prime x)
    (hsq : ¬∃ a, a^2=x) :
    ∃ p q : ℕ, x=p*q ∧ p.Prime ∧ q.Prime ∧ ends D x = {clip D p, clip D q} := by
  obtain ⟨q,hq⟩ := Nat.minFac_dvd x
  let p := x.minFac
  change x = p*q at hq
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hqp : q.Prime := by
    have hq1 : q ≠ 1 := by
      intro eq
      rw [eq,mul_one] at hq
      rw [hq] at he; exact he hp
    have hqpos : 0 < q := Nat.pos_of_ne_zero (by intro eq; rw [eq,mul_zero] at hq; omega)
    by_contra hn
    have hle : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hq1).two_le
      ((Nat.minFac_dvd q).trans (by rw [hq]; exact Nat.dvd_mul_left q p : q ∣ x))
    have hsq' := (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self hqpos hn)
    apply (not_le_of_gt hfac)
    change p^3 ≤ x
    calc
      _ = p * p^2 := pow_succ' p 2
      _ ≤ p*q := Nat.mul_le_mul_left p hsq'
      _ = x := hq.symm
  have hpD : p ≤ D := by
    have hh : p^2 ≤ x := Nat.minFac_sq_le_self (by omega) he
    by_contra! hh'
    have := Nat.pow_lt_pow_left hh' (by decide : 2 ≠ 0)
    omega
  refine ⟨p,q,hq,hp,hqp,?_⟩
  have hn : p ≠ q := fun eq => hsq ⟨p, by rw [sq]; exact (congrArg (p * ·) eq).trans hq.symm⟩
  have ve : vis D x = if q ≤ D then {p,q} else {p} := by
    ext r
    simp only [vis,mem_filter,mem_Icc]
    split
    · rename_i hu
      rw [mem_insert,mem_singleton]
      constructor
      · rintro ⟨_,hr,hrd⟩
        rw [hq,hr.dvd_mul,Nat.prime_dvd_prime_iff_eq hr hp,Nat.prime_dvd_prime_iff_eq hr hqp] at hrd
        exact hrd
      · rintro (rfl|rfl)
        · exact ⟨⟨hp.two_le,hpD⟩,hp,Nat.minFac_dvd _⟩
        · exact ⟨⟨hqp.two_le,hu⟩,hqp,by rw [hq]; exact Nat.dvd_mul_left _ _⟩
    · rename_i hu
      rw [mem_singleton]
      constructor
      · rintro ⟨⟨_,hrD⟩,hr,hrd⟩
        rw [hq,hr.dvd_mul,Nat.prime_dvd_prime_iff_eq hr hp,Nat.prime_dvd_prime_iff_eq hr hqp] at hrd
        omega
      · rintro rfl
        exact ⟨⟨hp.two_le,hpD⟩,hp,Nat.minFac_dvd _⟩
  unfold ends
  rw [ve]
  by_cases hu : q ≤ D
  · simp [clip,hpD,hu,hn]
  · simp [clip,hpD,hu,pair_comm]
end LayerRoad
namespace LayerRoad
def comp (A : Bag) := A.filter (fun x => ¬Nat.Prime x)
def cnt (A : Bag) (r : ℕ) := (A.filter (r ∣ ·)).card
def pr (A : Bag) := (A.filter Nat.Prime).card

theorem subcomp {S T : Bag} (hS : S ⊆ T) : comp S ⊆ comp T := filter_subset_filter _ hS
theorem ofcomp {S T : Bag} (hS : S ⊆ comp T) : comp S=S ∧ pr S=0 := by
  have h (x : ℕ) (hx : x ∈ S) := (mem_filter.mp (hS hx)).2
  exact ⟨filter_true_of_mem h,card_eq_zero.mpr (filter_false_of_mem h)⟩
theorem todeg {g : ℕ → Bag} {D : ℕ} {R A : Bag}
    (ma : ∀ x ∈ comp R, ∀ r, r ≠ 0 → (r ∈ g x ↔ 2 ≤ r ∧ r ≤ D ∧ r ∣ x))
    (hp : ∀ x ∈ R, D < x) (ha : A ⊆ R) {r : ℕ} (hr : r ≠ 0) :
    deg g (comp A) r = if 2 ≤ r ∧ r ≤ D then cnt A r else 0 := by
  unfold deg comp
  rw [sum_filter]
  split
  · rename_i h
    unfold cnt
    have hsum : (A.filter (r ∣ ·)).card = ∑ a ∈ A, if r ∣ a then 1 else 0 := by
      rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
    rw [hsum]
    apply sum_congr rfl
    intro x hx
    by_cases hq : Nat.Prime x
    · have nd : ¬ r ∣ x := by
        have := hp x (ha hx)
        rw [Nat.dvd_prime hq]
        omega
      simp [hq,nd]
    have iff' := ma x (mem_filter.mpr ⟨ha hx,hq⟩) r hr
    simp [hq,touch,iff',h.1,h.2]
  · rename_i h
    apply sum_eq_zero
    intro x hx
    split
    · rename_i hn
      apply ite_eq_right
      exact fun hm => h (let b := (ma x (mem_filter.mpr ⟨ha hx,hn⟩) r hr).mp hm; ⟨b.1,b.2.1⟩)
    · rfl
end LayerRoad
open Finset
namespace LayerRoad

def productEdge (v : ℕ → ℕ) (i : ℕ) := v i * v (i+1)
def chain (D : ℕ) (A B : Bag) (k : ℕ) (v : ℕ → ℕ) :=
    D < v 0 ∧ D < v (2*k+1) ∧
    (∀ i ≤ 2*k+1, (v i).Prime) ∧
    (∀ i ∈ Icc 1 (2*k), v i ≤ D) ∧
    (∀ i < 2*k+1, productEdge v i ∈ (if i % 2=0 then A else B)) ∧
    Set.InjOn (productEdge v) (↑(range (2*k+1)) : Set ℕ)
theorem orient {D p q u v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : u ≠ v) (hh : ({clip D p,clip D q} : Bag) = {u,v}) :
    ∃ a b, a*b=p*q ∧ Nat.Prime a ∧ Nat.Prime b ∧ clip D a=u ∧ clip D b=v := by
  have hu : u ∈ ({clip D p,clip D q} : Bag) := by rw [hh];simp
  have hv : v ∈ ({clip D p,clip D q} : Bag) := by rw [hh];simp
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with h1|h1
  · exact ⟨p,q,rfl,hp,hq,h1.symm,(hv.resolve_left (by omega)).symm⟩
  · exact ⟨q,p,Nat.mul_comm _ _,hq,hp,h1.symm,(hv.resolve_right (by omega)).symm⟩
theorem chain_of_route {D k : ℕ} {A B : Bag}
    (fac : ∀ x ∈ A ∪ B, ∃ p q : ℕ, x=p*q ∧ p.Prime ∧ q.Prime ∧ ends D x = {clip D p, clip D q})
    (hr : route (ends D) A B 0 k) :
    ∃ v, chain D A B k v := by
  obtain ⟨w,e,h0,hl,hm,hin,he⟩ := hr
  have hw : w 0=0 := h0.elim id id
  have hv (i : ℕ) (hi : i < 2*k+1) :
      ∃ a b, a*b=e i ∧ Nat.Prime a ∧ Nat.Prime b ∧ clip D a=w i ∧ clip D b=w (i+1) := by
    obtain ⟨he',hn,ee⟩ := he i hi
    obtain ⟨p,q,hpq,hp,hq,hend⟩ := fac (e i) (by split at he' <;> simp [he'])
    rw [hpq]
    exact orient hp hq hn (hend.symm.trans ee)
  choose! a b hh using hv
  have ma := (hh 0 (by omega)).2.2.2.1
  have mb := (hh (2*k) (by omega)).2.2.2.2
  rw [hw] at ma
  rw [hl] at mb
  have ad : D < a 0 := by
    unfold clip at ma
    have := (hh 0 (by omega)).2.1.pos
    split at ma <;> omega
  have bd : D < b (2*k) := by
    unfold clip at mb
    have := (hh (2*k) (by omega)).2.2.1.pos
    split at mb <;> omega
  let v i := if i=2*k+1 then b (2*k) else a i
  have va (i) (hi : i < 2*k+1) : v i = a i := ite_eq_right (by omega)
  have vl : v (2*k+1)=b (2*k) := ite_eq_left rfl
  have vb (i) (hi : i < 2*k+1) : v (i+1) = b i := by
    by_cases heq : i=2*k
    · subst i; exact vl
    rw [va _ (by omega)]
    have hf := (hh i hi).2.2.2.2
    have ht := (hh (i+1) (by omega)).2.2.2.1
    have hz := hm (i+1) (mem_Icc.mpr (by omega))
    unfold clip at ht hf
    split at ht <;> split at hf <;> omega
  have eq (i) (hi : i < 2*k+1) : productEdge v i = e i := by
    rw [productEdge,va i hi,vb i hi]; exact (hh i hi).1
  refine ⟨v,by rw [va 0 (by omega)];exact ad,by rw [vl];exact bd,?_,?_,?_,?_⟩
  · intro i hi
    by_cases h : i=2*k+1
    · rw [h,vl]; exact (hh (2*k) (by omega)).2.2.1
    rw [va i (by omega)]; exact (hh i (by omega)).2.1
  · intro i hi
    have hn := hm i hi
    replace hi := mem_Icc.mp hi
    rw [va i (by omega)]
    have ht := (hh i (by omega)).2.2.2.1
    unfold clip at ht
    split at ht <;> omega
  · intro i hi
    rw [eq i hi]; exact (he i hi).1
  · intro i hi j hj hij
    rw [eq _ (mem_range.mp hi),eq _ (mem_range.mp hj)] at hij
    exact hin hi hj hij
end LayerRoad

open Finset
namespace LayerRoad
def edge (v : ℕ → ℕ → ℕ) (z : ℕ × ℕ) := productEdge (v z.1) z.2
def grid (t K : ℕ) := range t ×ˢ range (2*K+1)
theorem member {A B : Bag} {D k : ℕ} {v : ℕ → ℕ} (h : chain D A B k v) {i} (hi : i < 2*k+1) :
    productEdge v i ∈ A ∪ B := by
  have hh := h.2.2.2.2.1 i hi
  split at hh <;> simp [hh]
theorem liftChain {A B U V : Bag} {D k : ℕ} {v : ℕ → ℕ}
    (h : chain D U V k v) (ha : U ⊆ A) (hb : V ⊆ B) :
    chain D A B k v := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  refine ⟨a,b,c,d,?_,f⟩
  intro i hi
  have hh := e i hi
  split <;> rename_i hi0 <;> simp only [hi0,ite_true,ite_false] at hh
  · exact ha hh
  · exact hb hh
theorem leBudget {C A B : Bag} {D K t : ℕ}
    (hr : reg (ends D) C)
    (hs : ∀ x ∈ C, ends D x ⊆ range (D+1))
    (hf : ∀ x ∈ C, ∃ p q : ℕ, x=p*q ∧ p.Prime ∧ q.Prime ∧ ends D x = {clip D p, clip D q})
    (hl : ∀ {k v}, chain D C C k v → K ≤ k)
    (ha : A ⊆ C) (hb : B ⊆ C)
    (hd : Disjoint A B) (he : ∀ r, r ≠ 0 → deg (ends D) A r = deg (ends D) B r)
    (hc : B.card+t = A.card)
    (hu : A.card ≤ (K+1)*t) :
    A.card = (K+1)*t ∧
      ∃ v : ℕ → ℕ → ℕ, (∀ j<t, chain D A B K (v j)) ∧
        Set.InjOn (edge v) (↑(grid t K) : Set (ℕ × ℕ)) := by
  induction t generalizing A B with
  | zero =>
    refine ⟨by omega,fun _ _ => 0,by simp,?_⟩
    intro i hi; simp [grid] at hi
  | succ t ih =>
    obtain ⟨k,_,hr'⟩ := balance (fun x hx => hr x (ha hx)) (fun x hx => hs x (ha hx))
      (fun x hx => hr x (hb hx)) (fun x hx => hs x (hb hx)) hd (by omega) he
    obtain ⟨S,T,sa,tb,ca,cb,rt,ee⟩ := pull hr'
    have sc := sa.trans ha
    have tc := tb.trans hb
    obtain ⟨w,hw⟩ := chain_of_route (fun x hx => hf x (union_subset sc tc hx)) rt
    have lk := hl (liftChain hw sc tc)
    have de (r : ℕ) (hne : r ≠ 0) : deg (ends D) (A \ S) r = deg (ends D) (B \ T) r := by
      have e1 : deg (ends D) (A \ S) r + deg (ends D) S r = deg (ends D) A r := sum_sdiff sa
      have e2 : deg (ends D) (B \ T) r + deg (ends D) T r = deg (ends D) B r := sum_sdiff tb
      rw [ee r hne,he r hne] at e1
      omega
    rw [Nat.mul_succ] at hu ⊢
    have asd := card_sdiff_of_subset sa
    have btd := card_sdiff_of_subset tb
    have ha' := card_le_card sa
    have hb' := card_le_card tb
    obtain ⟨hsize,v,hv,hin⟩ := ih (A:=A \ S) (B:=B \ T) (sdiff_subset.trans ha)
      (sdiff_subset.trans hb) (hd.mono sdiff_subset sdiff_subset) de (by omega) (by omega)
    have keq : k=K := by omega
    rw [keq] at hw
    let f := fun j => if j=t then w else v j
    have sep (i j r : ℕ) (hi : i < 2*K+1) (hj : j<t) (hh : r < 2*K+1) :
        productEdge w i ≠ productEdge (v j) r := by
      intro eq
      have hm := member hw hi
      rw [eq] at hm
      have hn := member (hv j hj) hh
      simp only [mem_union,mem_sdiff] at hm hn
      rcases hm with h|h <;> rcases hn with ⟨h',hn'⟩|⟨h',hn'⟩
      · contradiction
      · exact disjoint_left.mp hd (sa h) h'
      · exact disjoint_left.mp hd h' (tb h)
      · contradiction
    refine ⟨by omega,f,?_,?_⟩
    · intro j hj
      unfold f
      split
      · exact liftChain hw sa tb
      · exact liftChain (hv j (by omega)) sdiff_subset sdiff_subset
    · rintro ⟨i,r⟩ hi ⟨j,s⟩ hj hij
      simp only [grid,mem_coe,mem_product,mem_range] at hi hj
      simp only [edge,f] at hij
      split at hij <;> rename_i ieq <;> split at hij <;> rename_i jeq
      · have h := hw.2.2.2.2.2 (mem_range.mpr hi.2) (mem_range.mpr hj.2) hij
        exact Prod.ext (ieq.trans jeq.symm) h
      · exact False.elim (sep r j s hi.2 (by omega) hj.2 hij)
      · exact False.elim (sep s i r hj.2 (by omega) hi.2 hij.symm)
      · refine hin (show (i,r) ∈ grid t K from ?_) (show (j,s) ∈ grid t K from ?_) hij <;> simp only [grid,mem_product,mem_range] <;> omega
end LayerRoad

open LayerRoad


theorem Conjectures.TriangleLogSaving.Dc03 : (open scoped Classical in
∀ N D K : ℕ, 1 ≤ K → 1024 ≤ N → Even N →
let X := N/2
let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
(2*D < X ∧ 2^(K-1)*X ≤ D^2 ∧ D^2 < 2^K*X) →
let G := fun S : Finset ℕ => (S.filter Nat.Prime).card
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 D,
 (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card
∀ (S T : Finset ℕ) (t : ℕ), S ⊆ F → T ⊆ F → Disjoint S T → same S T →
 0 < t → G S = t → G T = 0 → S.card = (K+1)*t → T.card = S.card →
let d := Real.sqrt ((2:ℝ)^(K-1)*X)
let V : ℝ := (X:ℝ)/d
∃ v : ℕ → ℕ → ℕ,
 let e := fun j i => v j i * v j (i+1)
 let h := fun j (i : ℕ) => if i % 2=0 then Real.log (2^(i/2)*(v j i:ℝ)/d)
                          else Real.log (2^(i/2)*V/v j i)
 (∀ j < t, D < v j 0 ∧ D < v j (2*K+1) ∧
   (∀ i ≤ 2*K+1, (v j i).Prime ∧ h j i ∈ Set.Icc 0 (Real.log 2)) ∧
   (∀ i ∈ Finset.Icc 1 (2*K), v j i ≤ D) ∧
   ∀ i < 2*K+1, h j i ≤ h j (i+1) ∧ e j i ∈ (if i % 2=0 then T else S)) ∧
 let U := (Finset.range t) ×ˢ (Finset.range (2*K+1))
 Set.InjOn (fun z : ℕ × ℕ => e z.1 z.2) (↑U : Set (ℕ × ℕ)) ∧
 U.image (fun z => e z.1 z.2) = T ∪ S.filter (fun x => ¬x.Prime)) := by
  classical
  intro N D K hk hN hn X I R F hdk G same S T t hs ht hd hst _ gs gt cs ct d V
  have he : 2*X=N := by obtain ⟨m,hm⟩ := hn; unfold X; omega
  obtain ⟨hD,hkD,_⟩ := hdk
  have hx : 0 < X := by omega
  have hd' : X ≤ D^2 := (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))).trans hkD
  have hp (x : ℕ) (hx : x ∈ F) : D < x := by
    obtain ⟨hr,_⟩ := mem_filter.mp hx
    obtain ⟨hi,_⟩ := mem_filter.mp hr
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hi
    omega
  let C := comp F
  have aux (x : ℕ) (hx : x ∈ C) : (ends D x).card=2 ∧ ends D x ⊆ range (D+1) ∧
      (∀ r, r ≠ 0 → (r ∈ ends D x ↔ 2 ≤ r ∧ r ≤ D ∧ r ∣ x)) ∧
      (∃ p q : ℕ, x=p*q ∧ p.Prime ∧ q.Prime ∧ ends D x = {clip D p,clip D q}) ∧
      (X ≤ 2*x ∧ x < X) := by
    obtain ⟨hf,he'⟩ := mem_filter.mp hx
    obtain ⟨hr,hsq⟩ := mem_filter.mp hf
    obtain ⟨hi,_,hm⟩ := mem_filter.mp hr
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hi
    obtain ⟨a,b,c⟩ := model hd' (hp x hf) (by omega) (by omega) (by omega) he'
    exact ⟨a,b,c,factors hd' (by omega) (by omega) (by omega) he' hsq, by omega⟩
  have geo {k : ℕ} {v : ℕ → ℕ} (h : chain D C C k v) :=
    geometry v hk hx hkD h.1 h.2.1 h.2.2.1 (fun i hi =>
      (aux (productEdge v i) (by simpa using member h hi)).2.2.2.2)
  have eq (r : ℕ) (hr : r ≠ 0) : deg (ends D) (comp T) r = deg (ends D) (comp S) r := by
    have m := fun x h => (aux x h).2.2.1
    rw [todeg m hp ht hr,todeg m hp hs hr]
    split
    · rename_i h
      exact (hst r (mem_Icc.mpr (by omega))).symm
    · rfl
  have es : (comp S).card + t = S.card := by
    unfold G at gs
    rw [← gs,Nat.add_comm]
    exact card_filter_add_card_filter_not Nat.Prime
  have et : comp T = T := by
    unfold G at gt
    apply filter_true_of_mem
    intro x hx hv
    exact (notMem_empty x) ((card_eq_zero.mp gt) ▸ (show x ∈ T.filter Nat.Prime from mem_filter.mpr ⟨hx,hv⟩))
  have st := subcomp hs
  have tt := subcomp ht
  rw [et] at eq tt
  obtain ⟨_,v,hv,hin⟩ := leBudget (D:=D) (K:=K) (C:=C) (t:=t)
    (fun x h => (aux x h).1) (fun x h => (aux x h).2.1)
    (fun x h => (aux x h).2.2.2.1) (fun h => (geo h).1)
    tt st (hd.symm.mono (by exact fun _ hx => hx) (filter_subset _ _)) eq
    (es.trans ct.symm) (ct.trans cs).le
  refine ⟨v,?_⟩
  intro e ht'
  have htEq (j i : ℕ) : ht' j i = Real.log (rise X d (v j) i) := by
    unfold ht' rise
    split <;> rfl
  refine ⟨?_,?_⟩
  · intro j hj
    have c := hv j hj
    have h := (geo (liftChain c tt st)).2 rfl
    refine ⟨c.1,c.2.1,fun i hi => ⟨c.2.2.1 i hi,by rw [htEq]; exact h.1 i hi⟩,c.2.2.2.1,?_⟩
    intro i hi
    refine ⟨by rw [htEq,htEq]; exact h.2 i hi,?_⟩
    have hmem := c.2.2.2.2.1 i hi
    split at hmem
    · rename_i hf; rw [ite_eq_left hf]; exact hmem
    · rename_i hf; rw [ite_eq_right hf]; exact (mem_filter.mp hmem).1
  · intro U
    refine ⟨hin,?_⟩
    change (grid t K).image (edge v) = T ∪ comp S
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨⟨j,i⟩,hm,rfl⟩ := mem_image.mp hz
      simp only [grid,mem_product,mem_range] at hm
      exact member (hv j hm.1) hm.2
    rw [card_image_of_injOn hin,card_union_of_disjoint (show Disjoint T (comp S) from hd.symm.mono (by exact fun _ hx => hx) (filter_subset _ _)),grid,card_product,card_range,card_range,ct]
    have ec : S.card=K*t+t := by rw [cs,Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_comm t,Nat.add_mul, Nat.one_mul,Nat.mul_assoc]
    omega
