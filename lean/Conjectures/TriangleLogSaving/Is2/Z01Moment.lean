import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z14ProbGrid
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z24Clock

section PartMoment
/- Weighted extension of the BN05 exposure argument, tracing back to
BH04.Moment (be9ab8b43). Each fresh slot spends its own degree. -/
noncomputable section
namespace Extend
open Finset BH04 Quarter Shape
open scoped Classical

variable {E : Type} [Fintype E] [DecidableEq E] {q b : E → ℝ} {k m : ℕ} {A S : ℝ}
variable {d : E → ℕ}

def grade (d : E → ℕ) (k : ℕ) := univ.filter fun J : Finset E => ∑ i ∈ J, d i = k
lemma grade_eq {J : Finset E} : J ∈ grade d k ↔ ∑ i ∈ J, d i = k := by simp [grade]
lemma card_grade (hd : ∀ i, 1 ≤ d i) {J : Finset E} (hj : ∑ i ∈ J, d i = k) : J.card ≤ k :=
  (by simpa using sum_le_sum (s:=J) (fun i _ => hd i) : J.card ≤ ∑ i ∈ J, d i).trans_eq hj

def noise (d : E → ℕ) (q : E → ℝ) (k : ℕ) (c : Finset E → ℝ) (ω : E → Bool) :=
  ∑ J ∈ grade d k, c J * ∏ e ∈ J, etaE q e ω

theorem moment (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (hd : ∀ i, 1 ≤ d i)
    (hb : ∀ i, 0 ≤ b i) (hS : 1 ≤ S) (hf : ∀ e, q e ≤ (S^2)^(d e) * b e)
    (c : Finset E → ℝ) (hA : 0 ≤ A)
    (he : ∀ T : Finset E, T.card ≤ 2*m*k → expose b c (grade d k) T ≤ A) :
    probE q (fun ω => (noise d q k c ω) ^ (2*m)) ≤ (S^k * A) ^ (2*m) := by
  unfold noise
  let P := grade d k
  have hexpand : ∀ ω, (∑ J ∈ P, c J * ∏ e ∈ J, etaE q e ω) ^ (2 * m) =
      ∑ tuple : Fin (2 * m) → P,
        (∏ i : Fin (2 * m), c (tuple i).val) *
        (∏ e : E, etaE q e ω ^ ((Finset.univ.filter fun i : Fin (2 * m) => e ∈ (tuple i).val).card)) := by
    intro ω
    rw [Finset.sum_pow']
    have hbij : ∑ tuple ∈ (Finset.univ : Finset (Fin (2 * m) → Finset E)).filter
          (fun t => ∀ i, t i ∈ P), ∏ i : Fin (2 * m), (c (tuple i) * ∏ e ∈ tuple i, etaE q e ω) =
        ∑ tuple : Fin (2 * m) → P,
          ∏ i : Fin (2 * m), (c (tuple i).val * ∏ e ∈ (tuple i).val, etaE q e ω) := by
      refine Finset.sum_bij (fun t ht i => ⟨t i, (Finset.mem_filter.mp ht).2 i⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => funext fun i => congrArg Subtype.val (congrFun h i))
        (fun t _ => ⟨fun i => (t i).val, by simp [(fun i => (t i).prop)], by funext i; rfl⟩)
        (fun _ _ => rfl)
    rw [show ∑ tuple ∈ Fintype.piFinset (fun _ : Fin (2 * m) => P),
        ∏ i : Fin (2 * m), (c (tuple i) * ∏ e ∈ tuple i, etaE q e ω) =
        ∑ tuple ∈ (Finset.univ : Finset (Fin (2 * m) → Finset E)).filter
          (fun t => ∀ i, t i ∈ P), ∏ i : Fin (2 * m), (c (tuple i) * ∏ e ∈ tuple i, etaE q e ω) by
      congr 1; ext t; simp [Fintype.mem_piFinset]]
    rw [hbij]
    refine Finset.sum_congr rfl fun tuple _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    trans ∏ i : Fin (2 * m), ∏ e : E, if e ∈ (tuple i).val then etaE q e ω else 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_filter]
      congr 1; ext e; simp
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [← Finset.prod_filter, Finset.prod_const]
  rw [show probE q (fun ω => (∑ J ∈ P, c J * ∏ e ∈ J, etaE q e ω) ^ (2 * m)) =
      ∑ tuple : Fin (2 * m) → P,
        (∏ i : Fin (2 * m), c (tuple i).val) *
        probE q (fun ω => ∏ e : E, etaE q e ω ^
          ((Finset.univ.filter fun i : Fin (2 * m) => e ∈ (tuple i).val).card)) by
    simp only [hexpand, probE_sum, probE_const_mul]]
  let mult (tuple : Fin (2 * m) → P) (e : E) : ℕ :=
    (Finset.univ.filter fun i : Fin (2 * m) => e ∈ (tuple i).val).card
  let supp (tuple : Fin (2 * m) → P) : Finset E :=
    Finset.univ.filter fun e => 2 ≤ mult tuple e

  have hpos := zero_le_one.trans hS
  have ht := tuple_bound (P:=P) k hb (fun J h => card_grade hd (grade_eq.mp h))
    (2*m) ∅ hA (by simpa using he)
  simp only [sdiff_empty] at ht
  rw [mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun tuple _ => ?_
  apply (le_abs_self _).trans
  rw [abs_mul,abs_prod,mul_left_comm ((S^k)^(2*m))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (probE_eta_pow_bound hq (mult tuple)).trans ?_
  split
  · exact mul_nonneg (by positivity) (prod_nonneg (fun e _ => hb e))
  · rename_i hno1
    have hsum_mult : ∑ e : E, mult tuple e * d e = 2 * m * k := by
      have : ∑ e : E, mult tuple e * d e =
          ∑ i : Fin (2 * m), ∑ e ∈ (tuple i).val, d e := by
        simp only [mult, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [←show univ.filter (· ∈ (tuple i).val) = (tuple i).val by ext; simp, sum_filter]
        simp
      rw [this]
      have hg : ∀ i : Fin (2 * m), ∑ e ∈ (tuple i).val, d e = k :=
        fun i => grade_eq.mp (tuple i).prop
      simp [hg]
    have hhigh : 2 * ∑ e ∈ supp tuple, d e ≤ 2 * m * k := by
      rw [mul_sum,←hsum_mult]
      exact (sum_le_sum (s:=supp tuple) fun e he =>
        Nat.mul_le_mul_right (d e) (mem_filter.mp he).2).trans
          (sum_le_sum_of_subset (subset_univ _))
    have hu : supp tuple = touched tuple := by
      ext e
      simp only [touched,supp,mem_biUnion,mem_filter,mem_univ,true_and]
      have hmem : 0 < mult tuple e ↔ ∃ i, e ∈ (tuple i).val := by
        simp [mult,card_pos,Finset.Nonempty]
      rw [←hmem]
      have hn : mult tuple e ≠ 1 := fun h => hno1 ⟨e,h⟩
      omega
    rw [←hu]
    apply (prod_le_prod₀ (s:=supp tuple) (fun i _ => (hq i).1) (fun i _ => hf i)).trans
    rw [prod_mul_distrib,prod_pow_eq_pow_sum]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => hb i)
    rw [←pow_mul,←pow_mul]
    exact pow_le_pow_right₀ hS (by nlinarith)

end Extend
end
end PartMoment

section PartRecords
noncomputable section
namespace Extend
open Shape Finset
open scoped Classical

structure Record where
  key : Type
  [fin : Fintype key]
  p : key → ℕ
  d : key → ℕ
  prime : ∀ i, (p i).Prime
  pos : ∀ i, 1 ≤ d i
  unique : ∀ i j, p i = p j → d i = d j → i = j

instance (a : Record) : Fintype a.key := a.fin
namespace Record
variable (a : Record) {k n : ℕ}

def wt (s : Finset a.key) := ∑ i ∈ s, a.d i
def number (s : Finset a.key) := ∏ i ∈ s, a.p i
def fiber (k n : ℕ) := (grade a.d k).filter fun s => a.number s = n
lemma mem_fiber {s : Finset a.key} : s ∈ a.fiber k n ↔ a.wt s = k ∧ a.number s = n := by
  rw [fiber,mem_filter,grade_eq,wt]
lemma divides (hp : n.Prime) (s : Finset a.key) (hn : n ∣ a.number s) :
    ∃ i ∈ s, a.p i = n := by
  induction s using Finset.induction_on with
  | empty => exact (hp.not_dvd_one (by simpa [number] using hn)).elim
  | @insert i s hi ih =>
    rw [number,prod_insert hi] at hn
    rcases hp.dvd_mul.mp hn with hd|hd
    · exact ⟨i,mem_insert_self ..,((a.prime i).eq_one_or_self_of_dvd _ hd |>.resolve_left hp.ne_one).symm⟩
    obtain ⟨j,hj,he⟩ := ih hd
    exact ⟨j,mem_insert_of_mem hj,he⟩

lemma remove_mem {s : Finset a.key} {i : a.key} (h : s ∈ a.fiber k n) (hi : i ∈ s) :
    s.erase i ∈ a.fiber (k-a.d i) (n/a.p i) := by
  obtain ⟨rfl,rfl⟩ := a.mem_fiber.mp h
  rw [a.mem_fiber,wt,wt,number,number,←add_sum_erase s _ hi,←mul_prod_erase s _ hi,
    Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (a.prime i).pos]
  exact ⟨rfl,rfl⟩

theorem colored (k n : ℕ) : (a.fiber k n).card ≤ 2^k := by
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    by_cases h : n = 1
    · subst n
      have hs : a.fiber k 1 ⊆ {∅} := by
        intro s h
        rw [mem_singleton]
        by_contra hh
        obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hh
        exact (a.prime i).not_dvd_one ((a.mem_fiber.mp h).2 ▸
          (dvd_prod_of_mem a.p hi : a.p i ∣ a.number s))
      exact (card_le_card hs).trans (by rw [card_singleton];exact Nat.one_le_pow _ _ (by decide))
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    let v (r : ℕ) := (a.fiber k n).filter fun s => ∃ i ∈ s, a.p i = p ∧ k-a.d i = r
    have ht : a.fiber k n ⊆ (range k).biUnion v := by
      intro s hs
      obtain ⟨i,hi,he⟩ := a.divides hp s (by rwa [(a.mem_fiber.mp hs).2])
      have hw := single_le_sum (f:=a.d) (fun _ _ => Nat.zero_le _) hi
      rw [←show a.wt s = ∑ e ∈ s, a.d e from rfl,(a.mem_fiber.mp hs).1] at hw
      exact mem_biUnion.mpr ⟨k-a.d i,mem_range.mpr (by have := a.pos i;omega),
        mem_filter.mpr ⟨hs,i,hi,he,rfl⟩⟩
    apply (card_le_card ht).trans
    apply card_biUnion_le.trans
    have hu : ∑ r ∈ range k, (2:ℕ)^r ≤ 2^k := by rw [Nat.geomSum_eq (by decide : 2 ≤ 2)];simp
    refine le_trans (sum_le_sum ?_) hu
    intro r hr
    have hl := mem_range.mp hr
    by_cases he : ∃ i, a.p i = p ∧ a.d i = k-r
    · obtain ⟨i,hp',hd'⟩ := he
      have hmem {s} (hs : s ∈ v r) : i ∈ s := by
        obtain ⟨hs',j,hj,hj',hr'⟩ := mem_filter.mp hs
        have hw := single_le_sum (f:=a.d) (fun _ _ => Nat.zero_le _) hj
        rw [←show a.wt s = ∑ e ∈ s, a.d e from rfl,(a.mem_fiber.mp hs').1] at hw
        rwa [a.unique i j (hp'.trans hj'.symm) (by omega)]
      refine le_trans ?_ (ih r hl (n/p))
      refine card_le_card_of_injOn (fun s => s.erase i) (fun s hs => ?_) ?_
      · change s.erase i ∈ a.fiber r (n/p)
        simpa only [show k-a.d i = r by omega,hp'] using
          a.remove_mem (mem_filter.mp hs).1 (hmem hs)
      intro s hs t ht hh
      exact (insert_erase (hmem hs)).symm.trans ((congrArg (insert i) hh).trans (insert_erase (hmem ht)))
    have hz : v r = ∅ := eq_empty_iff_forall_notMem.mpr fun s hs => by
      obtain ⟨hs',i,hi,hi',h'⟩ := mem_filter.mp hs
      have hw := single_le_sum (f:=a.d) (fun _ _ => Nat.zero_le _) hi
      rw [←show a.wt s = ∑ e ∈ s, a.d e from rfl,(a.mem_fiber.mp hs').1] at hw
      exact he ⟨i,hi',by omega⟩
    simp [hz]
end Record
end Extend
end
end PartRecords

section PartColors
noncomputable section
namespace Extend.Record
open Finset BH04 Shape Quarter
open scoped Classical
variable (a : Record) {l m : ℕ} {N R δ B : ℝ} {c : Finset a.key → ℝ}
def active (c : Finset a.key → ℝ) (l : ℕ) :=
  (grade a.d l).filter fun s => c s ≠ 0
def close (c : Finset a.key → ℝ) (l : ℕ) (δ : ℝ) :=
  ∀ i ∈ a.active c l, ∀ j ∈ a.active c l,
    (a.number i:ℝ) - a.number j ≤ δ * a.number i
def cell (c : Finset a.key → ℝ) (l : ℕ) (t u : Finset a.key) :=
  (a.active c l).filter fun s => t ∩ s = u
lemma num_pos (s : Finset a.key) : (0:ℝ) < a.number s := by
  exact_mod_cast (prod_pos fun i _ => (a.prime i).pos : 0 < ∏ i ∈ s, a.p i)
lemma num_le (h : ∀ i, (a.p i:ℝ) ≤ N^a.d i) (s : Finset a.key) :
    (a.number s:ℝ) ≤ N^(a.wt s) := by
  rw [number,Nat.cast_prod,wt,←prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => h i)

variable {a} {s t u : Finset a.key}

lemma aux (hs : s ∈ a.cell c l t u) :
    a.wt (s \ t) = l - a.wt u ∧ s = (s \ t) ∪ u ∧
    (a.number s:ℝ) = a.number (s \ t) * (a.number u:ℝ) := by
  obtain ⟨ha,he⟩ := mem_filter.mp hs
  have hc := grade_eq.mp (mem_filter.mp ha).1
  have hd : Disjoint (s \ t) u := by
    rw [←he,disjoint_left]; exact fun i hi hi' => (mem_sdiff.mp hi).2 (mem_inter.mp hi').1
  have hu : s = (s \ t) ∪ u := by rw [←he];ext;simp;tauto
  refine ⟨?_,hu,?_⟩
  · rw [←hc,wt,wt,←Nat.add_sub_cancel (∑ i ∈ s \ t, a.d i) (∑ i ∈ u, a.d i),
      ←sum_union hd,←hu]
  unfold number
  rw [←Nat.cast_mul,←prod_union hd,←hu]

lemma color_count (t u : Finset a.key) (z : ℕ) :
    ((a.cell c l t u).filter fun s => a.number (s \ t) = z).card ≤ 2^(l-a.wt u) := by
  refine le_trans ?_ (a.colored _ z)
  refine card_le_card_of_injOn (fun s => s \ t) (fun s hs => ?_) ?_
  · obtain ⟨hl,hz⟩ := mem_filter.mp hs
    exact a.mem_fiber.mpr ⟨(aux hl).1,hz⟩
  intro i hi j hj h
  exact (aux (mem_filter.mp hi).1).2.1.trans ((congrArg (· ∪ u) h).trans (aux (mem_filter.mp hj).1).2.1.symm)

lemma cell_card (hp : 0 ≤ N) (h : ∀ i, (a.p i:ℝ) ≤ N^a.d i)
    (hδ : 0 ≤ δ) (hc : a.close c l δ) (t u : Finset a.key) :
    ((a.cell c l t u).card:ℝ) ≤ (1 + δ * N^(l-a.wt u))*2^(l-a.wt u) := by
  let I := (a.cell c l t u).image fun s => a.number (s \ t)
  have hi : (I.card:ℝ) ≤ 1 + δ * N^(l-a.wt u) := by
    refine card_span (m:=id) (Set.injOn_id _) (by positivity) ?_
    intro n hn p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    have hh := hc i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
    rw [(aux hi).2.2,(aux hj).2.2,←sub_mul,←mul_assoc] at hh
    apply (le_of_mul_le_mul_right hh (a.num_pos u)).trans
    exact mul_le_mul_of_nonneg_left ((a.num_le h _).trans_eq (by rw [(aux hi).1])) hδ
  have hu : (a.cell c l t u).card ≤ I.card * 2^(l-a.wt u) := by
    rw [card_eq_sum_card_fiberwise (f:=fun s => a.number (s \ t)) (t:=I)
      (fun s hs => mem_image_of_mem _ hs)]
    exact (sum_le_sum (s:=I) (fun z _ => color_count t u z)).trans_eq (by rw [sum_const,smul_eq_mul])
  apply le_trans _ (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (2:ℝ)^(l-a.wt u)))
  exact_mod_cast hu
end Extend.Record
end
end PartColors

section PartExposure
noncomputable section
namespace Extend.Record
open Finset Quarter Shape
open scoped Classical
variable {a : Record} {l m : ℕ} {N R δ B : ℝ} {c : Finset a.key → ℝ}

lemma cell_scale (hR : 1 ≤ R) (hn : R ≤ N) (hd : 0 ≤ δ)
    (he : δ * R^l ≤ 1) {d : ℕ} (h : d ≤ l) :
    (1 + δ * N^d) * (R/N)^d ≤ 2 := by
  have hp : 0 < N := by linarith
  have hr : 0 < R := by linarith
  rw [add_mul,one_mul,mul_assoc,←mul_pow,mul_div_cancel₀ _ hp.ne']
  have h1 : (R/N)^d ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hp).mpr hn)
  have h2 := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR h) hd).trans he
  linarith

lemma cell_cost (h : ∀ i, (a.p i:ℝ) ≤ N^a.d i) (hδ : 0 ≤ δ) (hc : a.close c l δ)
    (hR : 1 ≤ R) (hN : R ≤ N) (he : δ * R^l ≤ 1)
    (hB : 0 ≤ B) (hb : ∀ i ∈ a.active c l, |c i| ≤ B) (t u : Finset a.key) :
    (∑ J ∈ a.cell c l t u, |c J| * ∏ i ∈ J \ t, (R/N)^a.d i) ≤ 2*(2^l*B) := by
  have hr : 0 ≤ R := by linarith
  have hn : 0 ≤ N := hr.trans hN
  let v := l-a.wt u
  calc
    _ ≤ ∑ _J ∈ a.cell c l t u, B * (R/N)^v := by
      refine sum_le_sum fun J hJ => ?_
      rw [prod_pow_eq_pow_sum,←show a.wt (J \ t) = ∑ i ∈ J \ t, a.d i from rfl,(aux hJ).1]
      exact mul_le_mul_of_nonneg_right (hb _ (mem_filter.mp hJ).1) (by positivity)
    _ = ((a.cell c l t u).card:ℝ)*((R/N)^v*B) := by rw [sum_const,nsmul_eq_mul];ring
    _ ≤ (1+δ*N^v)*2^v*((R/N)^v*B) :=
      mul_le_mul_of_nonneg_right (cell_card hn h hδ hc t u) (by positivity)
    _ = ((1+δ*N^v)*(R/N)^v)*(2^v*B) := by ring
    _ ≤ _ := mul_le_mul (cell_scale hR hN hδ he (Nat.sub_le l _))
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le l _)) hB)
      (by positivity) (by norm_num)

lemma exposure (h : ∀ i, (a.p i:ℝ) ≤ N^a.d i) (hδ : 0 ≤ δ) (hc : a.close c l δ)
    (hR : 1 ≤ R) (hN : R ≤ N) (he : δ * R^l ≤ 1)
    (hB : 0 ≤ B) (hb : ∀ i ∈ a.active c l, |c i| ≤ B)
    (t : Finset a.key) (ht : t.card ≤ 2*m*l) :
    expose (fun i => (R/N)^a.d i) c (grade a.d l) t ≤ 2^(2*m*l)*(2*(2^l*B)) := by
  have hh : ∀ i ∈ a.active c l, t ∩ i ∈ t.powerset :=
    fun _ _ => mem_powerset.mpr (inter_subset_left ..)
  rw [expose,←sum_filter_of_ne (p:=fun J => c J ≠ 0)
    (fun J _ h => fun hj => h (by rw [hj,abs_zero,zero_mul]))]
  change (∑ J ∈ a.active c l, _) ≤ _
  rw [←sum_fiberwise_of_maps_to (g:=fun i => t ∩ i) hh]
  refine (sum_le_sum (s:=t.powerset) (fun u _ => cell_cost h hδ hc hR hN he hB hb t u)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht) (by positivity)

theorem chance {q : a.key → ℝ} {S X : ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (h : ∀ i, (a.p i:ℝ) ≤ N^a.d i) (hδ : 0 ≤ δ) (hc : a.close c l δ)
    (hR : 1 ≤ R) (hN : R ≤ N) (he : δ * R^l ≤ 1)
    (hB : 0 ≤ B) (hb : ∀ i ∈ a.active c l, |c i| ≤ B)
    (hS : 1 ≤ S) (hi : ∀ i, q i ≤ (S^2)^a.d i * (R/N)^a.d i)
    (hx : 0 < X) (m : ℕ) :
    High q ((S^l * (2^(2*m*l)*(2*(2^l*B)))/X)^(2*m))
        (fun ω => |noise a.d q l c ω| ≤ X) := by
  have hr : 0 ≤ R := zero_le_one.trans hR
  have hn := hr.trans hN
  exact high_tail hq (even_tail hq hx m
    (moment hq a.pos (fun _ => by positivity) hS hi c (by positivity)
      (exposure h hδ hc hR hN he hB hb)))
end Extend.Record
end
end PartExposure

section PartFrame
noncomputable section
namespace Extend
open Shape Finset Filter
open scoped Classical

def alpha := 1/2+chip
def beta := 1/2+chip/2
def limitQ := -1/2+4*chip
def capR (K : ℕ) := Real.exp (blockL K+1)
def liftR (K : ℕ) (r : ℝ) := Real.exp (r * blockL K)
def level (K l : ℕ) (r : ℝ) := Real.exp ((1/4+6*chip-r/2) * ledge K l)
def odds (K l : ℕ) := Real.exp (-100 * ledge K l)

structure Strong (K : ℕ) : Prop extends Scale K where
  vast : 10^80 ≤ blockL K
  depth : ∃ m : ℕ, 100 ≤ (m:ℝ)*chip ∧ 2*(m:ℝ)+10 ≤ chip*blockL K

lemma strong_event : ∀ᶠ K in atTop, Strong K := by
  obtain ⟨m,hm⟩ := exists_nat_gt (100/chip)
  filter_upwards [scale_event,head_event.eventually (eventually_ge_atTop (10^80)),
      head_event.eventually (eventually_ge_atTop ((2*(m:ℝ)+10)/chip))] with K hK h h'
  exact ⟨hK,h,m,((div_lt_iff₀ chip_pos).mp hm).le,by linarith [(div_le_iff₀ chip_pos).mp h']⟩

structure ArrayP (K : ℕ) extends Record where
  q : key → ℝ
  scale : Strong K
  window : ∀ i, ledge K (d i) ≤ Real.log (p i) ∧ Real.log (p i) ≤ (d i:ℝ)*(blockL K+1)
  rate : ∀ i, 0 ≤ q i ∧ q i ≤ Real.exp (limitQ * ledge K (d i))

variable {K m l : ℕ} {r : ℝ}
lemma alpha_above : 1/2 < alpha := by unfold alpha; linarith [chip_pos]
lemma beta_above : 1/2 < beta := by unfold beta;linarith [chip_pos]
lemma beta_below : beta < alpha := by unfold beta alpha;linarith [chip_pos]
lemma alpha_lt : alpha < 0.51 := by norm_num [alpha,chip]
lemma capR_pos (K : ℕ) : 0 < capR K := Real.exp_pos _
lemma level_pos (K l : ℕ) (r : ℝ) : 0 < level K l r := Real.exp_pos _
lemma odds_pos (K l : ℕ) : 0 < odds K l := Real.exp_pos _
lemma Strong.long (h : Strong K) (hl : 1 ≤ l) : 10^80 ≤ ledge K l :=
  h.vast.trans (le_mul_of_one_le_left h.toScale.Lpos.le (by exact_mod_cast hl))

namespace ArrayP
variable (a : ArrayP K)
lemma q01 (i : a.key) : 0 ≤ a.q i ∧ a.q i ≤ 1 :=
  ⟨(a.rate i).1,(a.rate i).2.trans (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num [limitQ,chip]) (mul_nonneg (Nat.cast_nonneg _) a.scale.toScale.Lpos.le)))⟩
lemma single_cap (i : a.key) : (a.p i:ℝ) ≤ capR K ^ a.d i := by
  have hu : 0 < (a.p i:ℝ) := by exact_mod_cast (a.prime i).pos
  rw [capR,←Real.exp_nat_mul,←Real.log_le_iff_le_exp hu];exact (a.window i).2
lemma number_log (s : Finset a.key) :
    Real.log (a.number s) = ∑ i ∈ s, Real.log (a.p i) := by
  rw [Record.number,Nat.cast_prod,Real.log_prod (fun i _ => by exact_mod_cast (a.prime i).ne_zero)]
lemma num_window {s : Finset a.key} (hs : s ∈ grade a.d l) :
    ledge K l ≤ Real.log (a.number s) ∧ Real.log (a.number s) ≤ (l:ℝ)*(blockL K+1) := by
  rw [a.number_log,←grade_eq.mp hs,ledge,Nat.cast_sum,sum_mul,sum_mul]
  exact ⟨sum_le_sum (fun i _ => (a.window i).1),sum_le_sum (fun i _ => (a.window i).2)⟩
end ArrayP
end Extend
end
end PartFrame
