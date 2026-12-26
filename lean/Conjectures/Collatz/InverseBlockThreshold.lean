import Mathlib
open Finset
namespace BI
def units (k : ℕ) := (range (3^(k+1))).filter fun z => z % 3 ≠ 0

def Good (j : ℕ) (g : ℕ → ℕ) (t : ℕ) : Prop :=
  (∀ a b : ℕ, a % (3^(j+1)) = b % (3^(j+1)) → g a = g b) ∧
  (∑ z ∈ units j, g z) = 2 * 3^j * t

def tail {k : ℕ} (J : Finset (Fin (k+1))) : Finset (Fin k) :=
  univ.filter fun i => i.succ ∈ J

def wt {B k : ℕ} (J : Finset (Fin (k+1))) (u : Fin (k+1) → Fin B) (v : Fin B) : ℕ :=
  if 0 ∈ J then if u 0 = v then B else 0 else 1

def child (b z : ℕ) := (2^b*z - 1)/3

def trans (b : ℕ) (g : ℕ → ℕ) (z : ℕ) :=
  if 2^b*z % 9 ∈ ({4,7} : Finset ℕ) then g (child b z) else 0

def score (B : ℕ) : (k : ℕ) → (Fin k → ℕ) → Finset (Fin k) → (Fin k → Fin B) → ℕ → ℕ
  | 0, _, _, _, _ => 1
  | k+1, h, J, u, z =>
    ∑ v : Fin B, wt J u v *
      (let b := B*h 0 + v.val + 1
       if 2^b*z % 3 = 1 ∧ (k = 0 ∨ 2^b*z % 9 ≠ 1) then
         score B k (fun i => h i.succ) (tail J) (fun i => u i.succ) (child b z)
       else 0)

def goal (B k : ℕ) := (B/3)^k * (B/2)

def gap {k : ℕ} (L : ℕ) (J : Finset (Fin k)) :=
  ∀ a : ℕ, ∃ j : ℕ, a ≤ j ∧ j ≤ a + L ∧ ∀ i ∈ J, i.val ≠ j

open scoped Classical in
noncomputable def paths (B k y : ℕ) (h : Fin k → ℕ) : Finset (Fin k → Fin B) :=
  let V : Finset (Fin k → Fin B) := Finset.univ; V.filter (fun v => ∃ z : ℕ → ℕ, z 0 = y ∧ ∀ i : Fin k, let b := B * h i + (v i).val + 1; 2 ^ b * z i.val % 3 = 1 ∧ (i.val + 1 = k ∨ 2 ^ b * z i.val % 9 ≠ 1) ∧ z (i.val + 1) = (2 ^ b * z i.val - 1) / 3)

private theorem paths_step {B k : ℕ} (y : ℕ) (h : Fin (k+1) → ℕ)
    (v : Fin (k+1) → Fin B) :
    v ∈ paths B (k+1) y h ↔
      let b := B*h 0 + (v 0).val + 1
      (2^b*y % 3 = 1 ∧ (k = 0 ∨ 2^b*y % 9 ≠ 1)) ∧
        (fun i => v i.succ) ∈ paths B k (child b y) (fun i => h i.succ) := by
  simp only [paths, mem_filter, mem_univ, true_and]
  let b := B*h 0 + (v 0).val + 1
  constructor
  · rintro ⟨z,hz,hstep⟩
    have e : 2^b*z 0 % 3 = 1 ∧ (0+1=k+1 ∨ 2^b*z 0 % 9 ≠ 1) ∧ z 1 = child b (z 0) :=
      hstep 0
    rw [hz] at e
    refine ⟨⟨e.1,e.2.1.imp (fun _ => by omega) id⟩,fun i => z (i+1),e.2.2,?_⟩
    intro i
    have hi := hstep i.succ
    exact ⟨hi.1,hi.2.1.imp (fun he => by simpa only [Fin.val_succ, Nat.add_right_cancel_iff] using he) id,
      hi.2.2⟩
  · rintro ⟨⟨hp,hq⟩,z,hz,hstep⟩
    let u : ℕ → ℕ := fun
      | 0 => y
      | i+1 => z i
    refine ⟨u,rfl,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨hp,hq.imp (fun he => by simp [he]) id,hz⟩
    · have hj := hstep j
      exact ⟨hj.1,hj.2.1.imp (fun he => by simp only [Fin.val_succ, Nat.add_right_cancel_iff]; exact he) id,
        hj.2.2⟩

private noncomputable def pinned (B k y : ℕ) (h : Fin k → ℕ) (J : Finset (Fin k))
    (u : Fin k → Fin B) := (paths B k y h).filter (fun v => ∀ i ∈ J, v i = u i)

private theorem pinned_step {B k : ℕ} (y : ℕ) (h : Fin (k+1) → ℕ) (J : Finset (Fin (k+1)))
    (u v : Fin (k+1) → Fin B) :
    v ∈ pinned B (k+1) y h J u ↔
      let b := B*h 0 + (v 0).val + 1
      ((0 ∈ J → u 0 = v 0) ∧ 2^b*y % 3 = 1 ∧ (k = 0 ∨ 2^b*y % 9 ≠ 1)) ∧
        (fun i => v i.succ) ∈ pinned B k (child b y) (fun i => h i.succ)
          (tail J) (fun i => u i.succ) := by
  simp only [pinned, mem_filter, paths_step, tail, mem_univ, true_and]
  constructor
  · rintro ⟨⟨he,hv⟩,hf⟩
    exact ⟨⟨fun h0 => (hf 0 h0).symm,he⟩,hv,fun i hi => hf i.succ hi⟩
  · rintro ⟨⟨h0,he⟩,hv,hf⟩
    refine ⟨⟨he,hv⟩,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact fun hz => (h0 hz).symm
    · exact hf j

private def prepend {B k : ℕ} (a : Fin B) (v : Fin k → Fin B) :
    Fin (k+1) → Fin B := Fin.cons a v

private theorem prepend_zero {B k : ℕ} (a : Fin B) (v : Fin k → Fin B) :
    prepend a v 0 = a := by simp [prepend]

private theorem prepend_tail {B k : ℕ} (a : Fin B) (v : Fin k → Fin B) :
    (fun i : Fin k => prepend a v i.succ) = v := by
  funext i
  simp [prepend]

private theorem pinned_fiber {B k : ℕ} (y : ℕ) (h : Fin (k+1) → ℕ)
    (J : Finset (Fin (k+1))) (u : Fin (k+1) → Fin B) (a : Fin B) :
    ((pinned B (k+1) y h J u).filter fun v => v 0 = a).card =
      let b := B*h 0 + a.val + 1
      if (0 ∈ J → u 0 = a) ∧ 2^b*y % 3 = 1 ∧ (k = 0 ∨ 2^b*y % 9 ≠ 1) then
        (pinned B k (child b y) (fun i => h i.succ) (tail J) (fun i => u i.succ)).card
      else 0 := by
  dsimp only
  split
  · rename_i he
    symm
    refine Finset.card_bij (fun v _ => prepend a v) ?_ ?_ ?_
    · intro v hv
      simp only [mem_filter,pinned_step,prepend_zero,prepend_tail]
      exact ⟨⟨he,hv⟩,True.intro⟩
    · intro v _ w _ h
      have e := congrArg (fun x : Fin (k+1) → Fin B => fun i : Fin k => x i.succ) h
      simpa only [prepend_tail] using e
    · intro v hv
      obtain ⟨ht,h0⟩ := mem_filter.mp hv
      have hv' := (pinned_step _ _ _ _ _).mp ht
      dsimp only at hv'
      rw [h0] at hv'
      refine ⟨fun i : Fin k => v i.succ,hv'.2,?_⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (prepend_zero _ _).trans h0.symm
      · simp [prepend]
  · rename_i he
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨ht,h0⟩ := mem_filter.mp hv
    have hv' := ((pinned_step _ _ _ _ _).mp ht).1
    rw [h0] at hv'
    exact he hv'

private theorem tail_eq_card {k : ℕ} (J : Finset (Fin (k+1))) :
    J.card = (tail J).card + if 0 ∈ J then 1 else 0 := by
  have he : J.erase 0 = (tail J).image Fin.succ := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [tail]
    · simp [tail]
  have hi : Function.Injective (Fin.succ : Fin k → Fin (k+1)) :=
    fun a b h => by simpa using h
  have hc := congrArg Finset.card he
  rw [card_image_of_injective _ hi] at hc
  by_cases h : 0 ∈ J
  · rw [ite_eq_left h, ← hc, card_erase_add_one h]
  · rw [ite_eq_right h, ← hc, erase_eq_of_notMem h, add_zero]

theorem score_eq (B k y : ℕ) (h : Fin k → ℕ) (J : Finset (Fin k)) (u : Fin k → Fin B) :
    score B k h J u y = ((paths B k y h).filter (fun v => ∀ i ∈ J, v i = u i)).card * B ^ J.card := by
  change score B k h J u y = (pinned B k y h J u).card * B ^ J.card
  induction k generalizing y with
  | zero =>
    have hJ : J = ∅ := by ext i; exact Fin.elim0 i
    have hp : paths B 0 y h = univ := by
      ext v
      simp only [paths, mem_filter, mem_univ, true_and, iff_true]
      exact ⟨fun _ => y, rfl, fun i => Fin.elim0 i⟩
    simp [score,pinned,hJ,hp]
  | succ k ih =>
    have hf : (pinned B (k+1) y h J u).card =
        ∑ a : Fin B, ((pinned B (k+1) y h J u).filter fun v => v 0 = a).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun v : Fin (k+1) → Fin B => v 0) (s := pinned B (k+1) y h J u) (fun _ _ => mem_univ _)
    rw [score, hf, Finset.sum_mul, tail_eq_card J, pow_add]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [pinned_fiber]
    dsimp only
    rw [ih]
    by_cases h0 : 0 ∈ J
    · by_cases eq : u 0 = a
      · simp only [wt,h0,eq,ite_true,true_implies,true_and,pow_one]
        split <;> ring
      · simp [wt,h0,eq]
    · simp only [wt,h0,ite_false,false_implies,true_and,pow_zero,one_mul,mul_one,ite_mul,zero_mul]

private def lastW (b z : ℕ) : ℕ := if 2^b*z % 3 = 1 then 1 else 0

private theorem last_step_ne (b z : ℕ) (hz : z % 3 ≠ 0) : 2^b*z % 3 ≠ 0 := by
  induction b with
  | zero => simpa using hz
  | succ b ih =>
    rw [pow_succ, mul_right_comm]
    omega

private theorem last_pair (b z : ℕ) (hz : z % 3 ≠ 0) :
    lastW b z + lastW (b+1) z = 1 := by
  have he := last_step_ne b z hz
  unfold lastW
  rw [pow_succ, mul_right_comm (2^b) 2 z]
  split_ifs <;> omega

private theorem last_count_pairs (b k z : ℕ) (hz : z % 3 ≠ 0) :
    (∑ i ∈ range (2*k), lastW (b+i+1) z) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, add_assoc,
      ← Nat.add_assoc b (2*k) 1, last_pair _ _ hz]

private theorem last_score (B : ℕ) (h : Fin 1 → ℕ) (J : Finset (Fin 1))
    (u : Fin 1 → Fin B) (z : ℕ) :
    score B 1 h J u z = ∑ v : Fin B, wt J u v * lastW (B*h 0 + v.val + 1) z := by
  simp [score,lastW]

theorem last_free (B : ℕ) (hb : 6 ∣ B) (h : Fin 1 → ℕ) (J : Finset (Fin 1))
    (u : Fin 1 → Fin B) (h0 : 0 ∉ J) (z : ℕ) (hz : z % 3 ≠ 0) :
    score B 1 h J u z = B/2 := by
  rw [last_score]
  simp only [wt,h0,ite_false, one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => lastW (B*h 0 + i + 1) z)]
  have he := last_count_pairs (B*h 0) (B/2) z hz
  rw [show 2*(B/2) = B by omega] at he
  exact he

private theorem last_W_pair (b : ℕ) : lastW b 1 + lastW b 2 = 1 := by
  have h := last_pair b 1 (by decide)
  have he : lastW (b+1) 1 = lastW b 2 := by simp [lastW,pow_succ]
  rwa [he] at h

private theorem last_mass (B : ℕ) (J : Finset (Fin 1)) (u : Fin 1 → Fin B) :
    (∑ v : Fin B, wt J u v) = B := by
  by_cases hj : 0 ∈ J <;> simp [wt,hj]

theorem last_good (B : ℕ) (hb : 6 ∣ B) (h : Fin 1 → ℕ) (J : Finset (Fin 1))
    (u : Fin 1 → Fin B) : Good 0 (score B 1 h J u) (B/2) := by
  constructor
  · intro a b he
    change a % 3 = b % 3 at he
    rw [last_score,last_score]
    refine sum_congr rfl fun v _ => ?_
    have hw (c : ℕ) : lastW c a = lastW c b := by
      unfold lastW
      rw [Nat.mul_mod, Nat.mul_mod (2^c) b, he]
    rw [hw]
  · rw [show units 0 = ({1,2} : Finset ℕ) by decide,
      sum_insert (by decide : (1:ℕ) ∉ ({2} : Finset ℕ)), sum_singleton,
      last_score,last_score,← sum_add_distrib]
    simp only [← mul_add,last_W_pair,mul_one,last_mass,pow_zero]
    omega

theorem pow_bij (k z : ℕ) (hz : z % 3 ≠ 0) :
    Set.BijOn (fun i : ℕ => 2^(i+1)*z % (3^(k+1))) (↑(range (2*3^k))) (↑(units k)) := by
  have hd : 3 ∣ 3^(k+1) := dvd_pow_self 3 (Nat.succ_ne_zero k)
  have hc : Nat.Coprime 3 z :=
    Nat.prime_three.coprime_iff_not_dvd.mpr (fun h => hz (Nat.mod_eq_zero_of_dvd h))
  have ht : Nat.Coprime 3 2 := by decide
  have ho : orderOf (2 : ZMod (3^(k+1))) = 2*3^k := by
    have hm : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
    have hdiv : 2 ∣ orderOf (2 : ZMod (3^(k+1))) := by
      have h := orderOf_map_dvd (ZMod.castHom hd (ZMod 3)).toMonoidHom (2 : ZMod (3^(k+1)))
      change orderOf (ZMod.castHom hd (ZMod 3) 2) ∣ orderOf (2 : ZMod (3^(k+1))) at h
      rwa [map_ofNat, hm] at h
    have hsq : orderOf ((2 : ZMod (3^(k+1)))^2) = 3^k := by
      convert ZMod.orderOf_one_add_prime Nat.prime_three (by decide) k using 1
      norm_num
    rw [orderOf_pow_of_dvd (by decide) hdiv] at hsq
    exact (Nat.mul_div_cancel' hdiv).symm.trans (congrArg (2 * ·) hsq)
  have hcard : (units k).card = 2*3^k := by
    have hu : units k = (range (3^(k+1))).filter (fun a => Nat.Coprime (3^(k+1)) a) := by
      ext a
      simp only [units, mem_filter, Nat.coprime_pow_left_iff (Nat.succ_pos k),
        Nat.prime_three.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero, ne_eq]
    rw [hu, ← Nat.totient_eq_card_coprime, Nat.totient_prime_pow_succ Nat.prime_three, mul_comm]
  let f := fun i : ℕ => 2^(i+1)*z % (3^(k+1))
  have hmap : Set.MapsTo f (↑(range (2*3^k))) (↑(units k)) := by
    intro i _
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
    dsimp only [f]
    rw [Nat.mod_mod_of_dvd _ hd]
    exact fun h => (Nat.prime_three.coprime_iff_not_dvd.mp
      ((ht.pow_right (i+1)).mul_right hc)) (Nat.dvd_of_mod_eq_zero h)
  have hinj : Set.InjOn f (↑(range (2*3^k))) := by
    intro i hi j hj hij
    change 2^(i+1)*z ≡ 2^(j+1)*z [MOD 3^(k+1)] at hij
    rw [pow_succ 2 i, pow_succ 2 j, mul_assoc, mul_assoc] at hij
    have hp := Nat.ModEq.cancel_right_of_coprime ((ht.mul_right hc).pow_left (k+1)) hij
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hp
    apply pow_injOn_Iio_orderOf (x := (2 : ZMod (3^(k+1)))) _ _ hp
    · rw [Set.mem_Iio, ho]
      exact mem_range.mp hi
    · rw [Set.mem_Iio, ho]
      exact mem_range.mp hj
  exact ⟨hmap, hinj, Finset.surjOn_of_injOn_of_card_le f hmap hinj (by rw [hcard, card_range])⟩


def pickV (g : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x % 9 ∈ ({4,7} : Finset ℕ) then g (x/3) else 0

lemma pick_period {k : ℕ} {g : ℕ → ℕ} {t : ℕ} (hg : Good k g t) (x : ℕ) :
    pickV g x = pickV g (x % 3^(k+2)) := by
  have hd : 9 ∣ 3^(k+2) := by rw [pow_add]; exact dvd_mul_left _ _
  unfold pickV
  rw [Nat.mod_mod_of_dvd x hd]
  split
  · apply hg.1
    rw [show 3^(k+2) = 3*3^(k+1) by ring, Nat.mod_mul_right_div_self, Nat.mod_mod]
  · rfl

lemma step_pick (b z : ℕ) (g : ℕ → ℕ) :
    trans b g z = pickV g (2^b*z) := by
  unfold trans pickV
  split
  · rename_i h
    simp only [mem_insert, mem_singleton] at h
    exact congrArg g (by unfold child; omega)
  · rfl

lemma pick_sum (k : ℕ) (g : ℕ → ℕ) :
    ∑ x ∈ units (k+1), pickV g x = ∑ x ∈ units k, g x := by
  unfold pickV
  rw [← sum_filter]
  refine sum_nbij' (fun x => x/3) (fun u => 3*u+1) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals
    simp only [units, mem_filter, mem_range, mem_insert, mem_singleton,
      show 3^(k+1+1) = 3^(k+1)*3 by ring]
    intros
    omega

lemma pow_unit (b z : ℕ) (hz : z % 3 ≠ 0) : 2^b*z % 3 ≠ 0 := by
  simp only [ne_eq, ← Nat.dvd_iff_mod_eq_zero] at hz ⊢
  intro h
  rcases Nat.prime_three.dvd_mul.mp h with h | h
  · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  · exact hz h


lemma orbit_sum (k z : ℕ) (hz : z % 3 ≠ 0) {g : ℕ → ℕ} {t : ℕ}
    (hg : Good k g t) :
    (∑ i ∈ range (2*3^(k+1)), trans (i+1) g z) = 2 * 3^k * t := by
  have H := pow_bij (k+1) z hz
  rw [← hg.2, ← pick_sum]
  refine sum_nbij _ (fun x hx => H.1 hx) H.2.1 H.2.2 ?_
  intro i _
  rw [step_pick, pick_period hg]

theorem free_sum (j B t z a : ℕ) (g : ℕ → ℕ) (hg : Good j g t)
    (hd : 2*3^(j+1) ∣ B) (hz : z % 3 ≠ 0) :
    (∑ v : Fin B, trans (B*a+v.val+1) g z) = B/3 * t := by
  let L := 2*3^(j+1)
  have blk (r : ℕ) :
      (∑ i ∈ range L, trans (r+i+1) g z) = 2*3^j*t := by
    rw [← orbit_sum j (2^r*z) (pow_unit r z hz) hg]
    refine sum_congr rfl fun i _ => ?_
    rw [step_pick, step_pick, show r+i+1 = i+1+r by omega, pow_add, mul_assoc]
  have sums (r m : ℕ) :
      (∑ i ∈ range (L*m), trans (r+i+1) g z) = m * (2*3^j*t) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, sum_range_add, ih, Nat.succ_mul m]
      congr 1
      simpa only [add_assoc] using blk (r+L*m)
  obtain ⟨m, hm⟩ := hd
  rw [Fin.sum_univ_eq_sum_range (fun i => trans (B*a+i+1) g z), hm, sums]
  rw [show 2*3^(j+1)*m = m*(2*3^j)*3 by ring, Nat.mul_div_cancel _ (by decide : 0 < 3)]
  ring


lemma score_trans {B k : ℕ} (h : Fin (k+2) → ℕ) (J : Finset (Fin (k+2)))
    (u : Fin (k+2) → Fin B) (z : ℕ) :
    score B (k+2) h J u z = ∑ v : Fin B, wt J u v *
       trans (B*h 0+v.val+1)
         (score B (k+1) (fun i => h i.succ) (tail J) (fun i => u i.succ)) z := by
  rw [score]
  refine sum_congr rfl fun v _ => ?_
  dsimp only [trans]
  have he (y : ℕ) : (y % 3 = 1 ∧ (k+1 = 0 ∨ y % 9 ≠ 1)) ↔
      y % 9 ∈ ({4,7} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]
    omega
  simp only [he]

lemma score_pinned {B k : ℕ} (h : Fin (k+2) → ℕ) (J : Finset (Fin (k+2)))
    (u : Fin (k+2) → Fin B) (h0 : 0 ∈ J) (z : ℕ) :
    score B (k+2) h J u z =
       B * trans (B*h 0+(u 0).val+1)
         (score B (k+1) (fun i => h i.succ) (tail J) (fun i => u i.succ)) z := by
  rw [score_trans, sum_eq_single (u 0)]
  · simp [wt,h0]
  · intro v _ hv
    simp [wt,h0,Ne.symm hv]
  · simp

lemma child_ok {b z : ℕ} (h : 2^b*z % 9 ∈ ({4,7} : Finset ℕ)) :
    child b z % 3 ≠ 0 := by
  simp only [mem_insert, mem_singleton] at h
  unfold child
  omega

lemma sum_units_zero (g : ℕ → ℕ) (t : ℕ)
    (hu : ∀ z, z % 3 ≠ 0 → g z = t)
    (hn : ∀ z, z % 3 = 0 → g z = 0) : Good 0 g t := by
  refine ⟨?_,?_⟩
  · intro a b hab
    change a % 3 = b % 3 at hab
    by_cases h : a % 3 = 0
    · rw [hn a h, hn b (hab ▸ h)]
    · rw [hu a h, hu b (hab ▸ h)]
  · rw [sum_congr (rfl : units 0 = units 0) (fun z hz => hu z (mem_filter.mp hz).2), sum_const, smul_eq_mul]
    rw [show (units 0).card = 2 by decide]
    simp

lemma gap_tail {L k : ℕ} {J : Finset (Fin (k+1))} (hg : gap L J) :
    gap L (tail J) := by
  intro a
  obtain ⟨j,h1,h2,h3⟩ := hg (a+1)
  refine ⟨j-1,by omega,by omega,?_⟩
  intro i hi
  have hh := h3 i.succ (mem_filter.mp hi).2
  rw [Fin.val_succ] at hh
  omega

lemma three_div {B : ℕ} (hb : 6 ∣ B) : 3 ∣ B := dvd_trans (by decide : 3 ∣ 6) hb

lemma last_div (k B : ℕ) (hb : 6 ∣ B)
    (h : Fin (k+1) → ℕ) (J : Finset (Fin (k+1))) (u : Fin (k+1) → Fin B)
    (hj : ∀ i : Fin (k+1), i ∈ J ↔ i.val < k)
    (z : ℕ) (hz : z % 3 ≠ 0) :
    B^k*(B/2) ∣ score B (k+1) h J u z := by
  induction k generalizing z with
  | zero =>
    rw [last_free B hb h J u (by simp [hj]) z hz, pow_zero, one_mul]
  | succ k ih =>
    rw [score_pinned h J u (by simp [hj]), pow_succ', mul_assoc]
    apply Nat.mul_dvd_mul_left
    unfold trans
    split
    next hv =>
      apply ih _ _ _ _ _ (child_ok hv)
      simp [tail, hj]
    · exact dvd_zero _

lemma pin_div (L B : ℕ) (hb : 6 ∣ B)
    (h : Fin (L+2) → ℕ) (J : Finset (Fin (L+2))) (u : Fin (L+2) → Fin B)
    (hj : ∀ i : Fin (L+2), i ∈ J ↔ 0 < i.val ∧ i.val ≤ L) (z : ℕ) :
    B^L*(B/2) ∣ score B (L+2) h J u z := by
  rw [score_trans]
  refine dvd_sum fun v _ => dvd_mul_of_dvd_right ?_ _
  unfold trans
  split
  next hv =>
    refine last_div L B hb _ _ _ ?_ _ (child_ok hv)
    intro i
    simp [tail, hj]
  · exact dvd_zero _

lemma arithmetic_div {L B : ℕ} (hp : 0 < B) (hb : 6 ∣ B)
    (h : B^L*(B/2) ∣ goal B (L+1)) : 2*3^(L+1) ∣ B := by
  have e3 := Nat.mul_div_cancel' (three_div hb)
  have he : 2 ∣ B := dvd_trans (by decide : 2 ∣ 6) hb
  have e2 := Nat.mul_div_cancel' he
  have hh : 0 < B/2 := by omega
  have h3 : 0 < B/3 := by omega
  unfold goal at h
  have h1 := Nat.dvd_of_mul_dvd_mul_right hh h
  rw [← e3, mul_pow, e3, pow_succ] at h1
  have h2 := Nat.dvd_of_mul_dvd_mul_left (show 0 < (B/3)^L by positivity)
    (by simpa only [mul_comm (3^L)] using h1 : (B/3)^L * (3^L) ∣ (B/3)^L * (B/3))
  have h4 : 3^(L+1) ∣ B := by
    rw [pow_succ']
    exact e3 ▸ Nat.mul_dvd_mul_left 3 h2
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime 2 3).pow_right _) he h4
lemma step_bal {k : ℕ} {g : ℕ → ℕ} {t : ℕ} (hg : Good k g t) (b B : ℕ) (hb : 6 ∣ B) :
    Good (k+1) (fun z => B * trans b g z) (B/3*t) := by
  let M := 3^(k+2)
  let f (z : ℕ) := 2^b*z % M
  have hstep (z : ℕ) : trans b g z = pickV g (f z) :=
    (step_pick _ _ _).trans (pick_period hg _)
  constructor
  · intro x y he
    dsimp only
    rw [hstep, hstep]
    apply congrArg (B*·)
    exact congrArg (pickV g) (show f x = f y from Nat.ModEq.mul_left _ he)
  · have hm : ∀ x ∈ units (k+1), f x ∈ units (k+1) := by
      intro x hx
      simp only [units, mem_filter, mem_range] at hx ⊢
      refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
      unfold f M
      rw [Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]
      exact pow_unit _ _ hx.2
    have hi : Set.InjOn f ↑(units (k+1)) := by
      intro x hx y hy he
      have hc : M.Coprime (2^b) :=
        ((show Nat.Coprime 3 2 by decide).pow_left (k+2)).pow_right b
      have hxy : x % M = y % M := Nat.ModEq.cancel_left_of_coprime hc he
      rwa [Nat.mod_eq_of_lt (show x < M from mem_range.mp (mem_filter.mp hx).1),
           Nat.mod_eq_of_lt (show y < M from mem_range.mp (mem_filter.mp hy).1)] at hxy
    have hi' : (units (k+1)).image f = units (k+1) :=
      eq_of_subset_of_card_le (image_subset_iff.mpr hm) (card_image_iff.mpr hi).ge
    rw [← mul_sum]
    calc
      _ = B * ∑ z ∈ units (k+1), pickV g (f z) := congrArg (B*·) (sum_congr rfl fun z _ => hstep z)
      _ = _ := by
        rw [← sum_image hi, hi', pick_sum, hg.2, pow_succ]
        have e3 := Nat.mul_div_cancel' (three_div hb)
        calc
          _ = 3*(B/3) * (2*3^k*t) := by rw [e3]
          _ = _ := by ring

lemma goal_succ (B k : ℕ) : goal B (k+1) = B/3 * goal B k := by
  unfold goal
  rw [pow_succ', mul_assoc]

lemma score_good (L B k : ℕ) (hb : 6 ∣ B) (hd : 2*3^(L+1) ∣ B)
    (h : Fin (k+1) → ℕ) (J : Finset (Fin (k+1))) (u : Fin (k+1) → Fin B)
    (hg : gap L J) (r : ℕ) (hr : ∀ i ∈ J, i.val ≠ r) :
    (∃ d ≤ r, Good d (score B (k+1) h J u) (goal B k)) ∧
    (0 ∉ J → ∀ z, z % 3 ≠ 0 → score B (k+1) h J u z = goal B k) := by
  induction k generalizing r with
  | zero =>
    simp only [goal, pow_zero, one_mul]
    exact ⟨⟨0,Nat.zero_le _,last_good B hb h J u⟩, last_free B hb h J u⟩
  | succ k ih =>
    let g := score B (k+1) (fun i => h i.succ) (tail J) (fun i => u i.succ)
    have ht (r' : ℕ) (hr' : ∀ i ∈ tail J, i.val ≠ r') :
        ∃ d ≤ r', Good d g (goal B k) :=
      (ih _ _ _ (gap_tail hg) _ hr').1
    rw [goal_succ]
    by_cases h0 : 0 ∈ J
    · have hp : 0 < r := Nat.pos_of_ne_zero (hr 0 h0).symm
      obtain ⟨d,hdr,hg'⟩ := ht (r-1) (by
        intro i hi
        have hne := hr i.succ (mem_filter.mp hi).2
        rw [Fin.val_succ] at hne
        omega)
      refine ⟨⟨d+1,by omega,?_⟩,fun hno => False.elim (hno h0)⟩
      rw [show score B (k+2) h J u = _ from funext (score_pinned h J u h0)]
      exact step_bal hg' _ B hb
    · obtain ⟨j,_,hj,hj'⟩ := gap_tail hg 0
      obtain ⟨d,hdj,hg'⟩ := ht j hj'
      have hdiv : 2*3^(d+1) ∣ B := dvd_trans
        (Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 (show d+1 ≤ L+1 by omega))) hd
      have huu (z : ℕ) (hz : z % 3 ≠ 0) :
          score B (k+2) h J u z = B/3*goal B k := by
        rw [score_trans]
        simp only [wt,ite_eq_right h0,one_mul]
        exact free_sum d B (goal B k) z (h 0) g hg' hdiv hz
      refine ⟨⟨0,Nat.zero_le _,sum_units_zero _ _ huu ?_⟩,fun _ => huu⟩
      intro z hz
      rw [score_trans]
      refine sum_eq_zero fun v _ => ?_
      unfold trans
      split
      next hv =>
        simp only [mem_insert, mem_singleton] at hv
        have h3 : 2^(B*h 0+v.val+1)*z % 3 = 0 := by rw [Nat.mul_mod, hz, mul_zero]; rfl
        omega
      · exact mul_zero _

theorem main_score (L B k : ℕ) (hb : 6 ∣ B) (hd : 2*3^(L+1) ∣ B)
    (h : Fin (k+1) → ℕ) (J : Finset (Fin (k+1))) (u : Fin (k+1) → Fin B)
    (hg : gap L J) (h0 : 0 ∉ J) (z : ℕ) (hz : z % 3 ≠ 0) :
    score B (k+1) h J u z = goal B k := by
  obtain ⟨r,_,_,hr⟩ := hg 0
  exact (score_good L B k hb hd h J u hg r hr).2 h0 z hz

end BI

theorem Conjectures.Collatz.InverseBlockThreshold : (by
  classical
  exact (∀ L B : ℕ, 0 < L → 0 < B → 6 ∣ B → ((2 * 3 ^ (L + 1) ∣ B) ↔ (∀ k y : ℕ, 0 < k → y % 3 ≠ 0 → ∀ h : Fin k → ℕ, let V : Finset (Fin k → Fin B) := Finset.univ; let A := V.filter (fun v => ∃ z : ℕ → ℕ, z 0 = y ∧ ∀ i : Fin k, let b := B * h i + (v i).val + 1; 2 ^ b * z i.val % 3 = 1 ∧ (i.val + 1 = k ∨ 2 ^ b * z i.val % 9 ≠ 1) ∧ z (i.val + 1) = (2 ^ b * z i.val - 1) / 3); ∀ J : Finset (Fin k), (∀ i ∈ J, 0 < i.val) → (∀ a : ℕ, ∃ j : ℕ, a ≤ j ∧ j ≤ a + L ∧ ∀ i ∈ J, i.val ≠ j) → ∀ u : Fin k → Fin B, (A.filter (fun v => ∀ i ∈ J, v i = u i)).card * B ^ J.card = A.card)))) := by
  classical
  intro L B _hL hp hb
  have total (k y : ℕ) (h : Fin (k+1) → ℕ) (u : Fin (k+1) → Fin B)
      (hy : y % 3 ≠ 0) : (BI.paths B (k+1) y h).card = BI.goal B k := by
    have hg : BI.gap 0 (∅ : Finset (Fin (k+1))) := by
      intro a
      exact ⟨a,le_rfl,le_rfl,by simp⟩
    have e := BI.main_score 0 B k hb hb h ∅ u hg (by simp) y hy
    rw [BI.score_eq] at e
    simpa using e
  constructor
  · intro hd k y hk hy h
    cases k with
    | zero => omega
    | succ k =>
      dsimp only
      intro J hJ hg u
      have h0 : 0 ∉ J := fun hi => Nat.lt_irrefl 0 (hJ 0 hi)
      have e := BI.main_score L B k hb hd h J u hg h0 y hy
      rw [BI.score_eq, ← total k y h u hy] at e
      exact e
  · intro H
    let h : Fin (L+2) → ℕ := fun _ => 0
    let u : Fin (L+2) → Fin B := fun _ => ⟨0,hp⟩
    let J := Finset.univ.filter (fun i : Fin (L+2) => 0 < i.val ∧ i.val ≤ L)
    have hj : ∀ i : Fin (L+2), i ∈ J ↔ 0 < i.val ∧ i.val ≤ L := by simp [J]
    have hg : BI.gap L J := by
      intro a
      by_cases ha : a = 0
      · refine ⟨0,by omega,by omega,?_⟩
        intro i hi
        exact ne_of_gt ((hj i).mp hi).1
      · refine ⟨a+L,by omega,le_rfl,?_⟩
        intro i hi
        have hle := ((hj i).mp hi).2
        omega
    have he : BI.score B (L+2) h J u 1 = BI.goal B (L+1) := by
      rw [BI.score_eq, ← total (L+1) 1 h u (by decide)]
      exact H (L+2) 1 (by omega) (by decide) h J (fun i hi => ((hj i).mp hi).1) hg u
    apply BI.arithmetic_div hp hb
    rw [← he]
    exact BI.pin_div L B hb h J u hj 1
