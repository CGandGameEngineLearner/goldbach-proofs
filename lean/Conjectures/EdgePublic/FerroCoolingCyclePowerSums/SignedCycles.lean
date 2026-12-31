import Mathlib
import Conjectures.EdgePublic.FerroCycleTiltPartition

/-
We use the static cycle question from EDGE-Public, quantum-ferromagnets-
cycles-diffusion V08 (Ar1), commit 966754083afb10833d85582cd4d2590ecd8db476.
The period bijection for orbit_card is adapted from millerice's FSM.orbCount
in FerroDiffusiveSpinDeficit (e24122372e, Apache-2.0).

A signed auxiliary colour lets us isolate a single rooted cycle.
Swapping the auxiliary colours on a complete cycle gives the cancellations
in the row and column sums. The rectangular identity converts those sums
into the rooted cycle count away from the endpoints.
-/

noncomputable section
namespace Cooling
open Equiv Equiv.Perm Finset Function
open scoped Classical

variable {X C : Type} [Fintype X] [DecidableEq X] [DecidableEq C]

def carry (S T : X → Prop) [DecidablePred S] [DecidablePred T] (h : Fintype.card (Subtype S) = Fintype.card (Subtype T)) :
    Subtype S ≃ Subtype T :=
  (Fintype.equivFin _).trans ((finCongr h).trans (Fintype.equivFin _).symm)

theorem carry_mul (S T U : X → Prop) [DecidablePred S] [DecidablePred T] [DecidablePred U] (h : Fintype.card (Subtype S) = Fintype.card (Subtype T))
    (k : Fintype.card (Subtype T) = Fintype.card (Subtype U)) (x : Subtype S) :
    carry T U k (carry S T h x) = carry S U (h.trans k) x := by
  simp only [carry, Equiv.trans_apply, Equiv.apply_symm_apply]
  congr 1

def route (σ : Perm X) (S : X → Prop) : Perm X :=
  Equiv.subtypeCongr (p := S ∘ σ) (q := S) (σ.subtypeEquiv fun _ => Iff.rfl)
    (carry (fun x => ¬ S (σ x)) (fun x => ¬ S x)
      (Fintype.card_congr (σ.subtypeEquiv (p := fun x => ¬ S (σ x)) (q := fun x => ¬ S x) fun _ => Iff.rfl)))

theorem route_yes (σ : Perm X) (S : X → Prop) (x : X) (h : S (σ x)) :
    route σ S x = σ x := by
  have h' : (S ∘ σ) x := h
  simp [route, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos h']

theorem route_no (σ : Perm X) (S : X → Prop) (x : X) (h : ¬ S (σ x)) :
    route σ S x = (carry (fun x => ¬ S (σ x)) (fun x => ¬ S x)
      (Fintype.card_congr (σ.subtypeEquiv (p := fun x => ¬ S (σ x)) (q := fun x => ¬ S x) fun _ => Iff.rfl)) ⟨x,h⟩).val := by
  have h' : ¬ (S ∘ σ) x := h
  simp [route, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg h']

theorem route_mul (σ τ : Perm X) (S : X → Prop) :
    route (σ * τ) S = route σ S * route τ (S ∘ σ) := by
  ext x
  rw [Perm.mul_apply]
  by_cases h : S (σ (τ x))
  · rw [route_yes (σ * τ) S x h, route_yes τ (S ∘ σ) _ h, route_yes _ _ _ h]
    rfl
  · rw [route_no (σ * τ) S x h, route_no τ (S ∘ σ) _ h]
    rw [route_no σ S _ (by exact Subtype.property (p := fun x => ¬ S (σ x)) _)]
    exact congrArg Subtype.val (carry_mul (fun x => ¬ S (σ (τ x))) (fun x => ¬ S (σ x)) (fun x => ¬ S x) (Fintype.card_congr (τ.subtypeEquiv (p := fun x => ¬ S (σ (τ x))) (q := fun x => ¬ S (σ x)) fun _ => Iff.rfl)) (Fintype.card_congr (σ.subtypeEquiv (p := fun x => ¬ S (σ x)) (q := fun x => ¬ S x) fun _ => Iff.rfl)) ⟨x,h⟩).symm

theorem route_loop (σ : Perm X) (S : X → Prop) (h : S ∘ σ = S) (x : X) :
    route σ S x = if S x then σ x else x := by
  have h' : S (σ x) = S x := congrFun h x
  by_cases hx : S x
  · rw [ite_eq_left hx, route_yes _ _ _ (h'.symm ▸ hx)]
  rw [ite_eq_right hx, route_no _ _ _ (by rw [h']; exact hx)]
  have c : (fun x => ¬ S (σ x)) = (fun x => ¬ S x) :=
    congrArg (fun p : X → Prop => fun x => ¬ p x) h
  suffices ∀ (T U : X → Prop) [DecidablePred T] [DecidablePred U] (_ : T = U)
      (hh : Fintype.card (Subtype T) = Fintype.card (Subtype U)) (z : Subtype T),
      (carry T U hh z).val = z.val from this _ _ c _ _
  rintro T _ d d' rfl hh z
  have : d = d' := Subsingleton.elim _ _
  subst d'
  simp [carry]

def phase (σ : Perm X) (S : X → Prop) : ℝ :=
  ((Perm.sign (route σ S) : ℤ) : ℝ)

theorem phase_mul (σ τ : Perm X) (S : X → Prop) :
    phase (σ * τ) S = phase σ S * phase τ (S ∘ σ) := by
  simp [phase, route_mul, Perm.sign_mul]

theorem phase_abs (σ : Perm X) (S : X → Prop) : |phase σ S| = 1 := by
  unfold phase
  rcases Int.units_eq_one_or (Perm.sign (route σ S)) with h|h <;> simp [h]

theorem phase_id (S : X → Prop) : phase 1 S = 1 := by
  have h : route 1 S = 1 := by
    ext x
    rw [route_loop 1 S rfl]
    simp
  simp [phase,h]

def mask (g : C) (w : X → C) : X → Prop := fun x => w x = g

theorem phase_swap (g : C) (w : X → C) {x y : X} (h : x ≠ y)
    (hx : w x = g) (hy : w y = g) : phase (swap x y) (mask g w) = -1 := by
  have hm : mask g w ∘ swap x y = mask g w := by
    funext z
    by_cases hz : z = x <;> by_cases ht : z = y <;>
      simp [mask, hz, ht, hx, hy, swap_apply_def]
  have e : route (swap x y) (mask g w) = swap x y := by
    ext z
    rw [route_loop _ _ hm]
    split_ifs with h'
    · rfl
    have hz : z ≠ x := by rintro rfl; exact h' hx
    have ht : z ≠ y := by rintro rfl; exact h' hy
    simp [swap_apply_def, hz, ht]
  simp [phase,e,sign_swap h]

theorem phase_swap_out (g : C) (w : X → C) {x y : X}
    (hx : w x ≠ g) (hy : w y ≠ g) : phase (swap x y) (mask g w) = 1 := by
  have hm : mask g w ∘ swap x y = mask g w := by
    funext z
    by_cases hz : z = x <;> by_cases ht : z = y <;>
      simp [mask, hz, ht, hx, hy, swap_apply_def]
  have e : route (swap x y) (mask g w) = 1 := by
    ext z
    rw [route_loop _ _ hm]
    split_ifs with h'
    · have hz : z ≠ x := by rintro rfl; exact hx h'
      have ht : z ≠ y := by rintro rfl; exact hy h'
      simp [swap_apply_def, hz, ht]
    rfl
  simp [phase,e]
end Cooling
end

noncomputable section
namespace Cooling
open Equiv Equiv.Perm Finset Function
open scoped Classical

variable {X C : Type} [Fintype X] [DecidableEq X] [DecidableEq C]
variable (σ : Perm X) (g b : C)

def cnt (w : X → C) (c : C) := (univ.filter fun x => w x = c).card

def sgn (w : X → C) : ℝ := (-1:ℝ)^(cnt w g) * phase σ (mask g w)

theorem cnt_le (w : X → C) (c : C) : cnt w c ≤ Fintype.card X := card_le_univ _

theorem cnt_total [Fintype C] (w : X → C) : ∑ c, cnt w c = Fintype.card X := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f:=w) (t:=univ) fun _ _ => mem_univ _]
  rfl

theorem cnt_reindex (w : X → C) : cnt (w ∘ σ) = cnt w := by
  funext c
  unfold cnt
  exact Finset.card_bij' (fun x _ => σ x) (fun x _ => σ.symm x)
    (fun x hx => by simpa using hx) (fun x hx => by simpa using hx)
    (fun x _ => σ.symm_apply_apply x) (fun x _ => σ.apply_symm_apply x)

theorem cnt_zero (w : X → C) (c : C) : cnt w c = 0 ↔ ∀ x, w x ≠ c := by
  simp [cnt, card_eq_zero, filter_eq_empty_iff]

theorem sgn_empty (w : X → C) (h : ∀ x, w x ≠ g) : sgn σ g w = 1 := by
  have hm : mask g w = fun _ => False := funext fun x => propext (iff_false_intro (h x))
  have e : route σ (fun _ => False) = 1 := by
    ext x
    rw [route_loop _ _ rfl]
    simp
  simp [sgn, phase, (cnt_zero w g).mpr h, hm, e]

theorem fixed_col {w : X → C} (h : w ∘ σ = w) {x y : X} (he : σ.SameCycle x y) :
    w y = w x := by
  obtain ⟨i,rfl⟩ := he.exists_nat_pow_eq
  clear he
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', Perm.mul_apply, show ∀ z, w (σ z) = w z from congrFun h, ih]

def orbit (x : X) : Finset X := univ.filter (σ.SameCycle x)

theorem mem_orbit (x y : X) : y ∈ orbit σ x ↔ σ.SameCycle x y := by simp [orbit]

theorem orbit_card (x : X) : (orbit σ x).card = minimalPeriod σ x := by
  have hp := σ.injective.mem_periodicPts x
  have hn := minimalPeriod_pos_of_mem_periodicPts hp
  symm
  rw [← Fintype.card_fin (minimalPeriod σ x), ← Fintype.card_coe (orbit σ x)]
  let f : Fin (minimalPeriod σ x) → ↥(orbit σ x) :=
    fun i => ⟨(σ : X → X)^[i.val] x, (mem_orbit _ _ _).mpr (by
      rw [← Perm.coe_pow]; exact SameCycle.rfl.pow_right)⟩
  refine Fintype.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro i j hij
    exact Fin.ext (iterate_injOn_Iio_minimalPeriod i.isLt j.isLt (congrArg Subtype.val hij))
  · rintro ⟨y,hy⟩
    obtain ⟨i,rfl⟩ := ((mem_orbit _ _ _).mp hy).exists_nat_pow_eq
    refine ⟨⟨Nat.mod i (minimalPeriod σ x),Nat.mod_lt i hn⟩,Subtype.ext ?_⟩
    change (σ : X → X)^[Nat.mod i _] x = (σ^i) x
    rw [Perm.coe_pow]
    exact iterate_mod_minimalPeriod_eq

theorem sign_cycle (x : X) :
    ((Perm.sign (σ.cycleOf x) : ℤ) : ℝ) = -(-1:ℝ)^(orbit σ x).card := by
  by_cases h : σ x = x
  · have e : orbit σ x = {x} := by
      ext y
      rw [mem_orbit, mem_singleton]
      exact ⟨fun h' => (h'.eq_of_left h).symm, fun he => he ▸ SameCycle.rfl⟩
    simp [(cycleOf_eq_one_iff _).mpr h, e]
  have e : (σ.cycleOf x).support = orbit σ x := by
    ext y
    rw [Perm.mem_support, cycleOf_apply, mem_orbit]
    split_ifs with hc
    · exact iff_of_true (mt hc.apply_eq_self_iff.mpr h) hc
    · simp [hc]
  rw [(σ.isCycle_cycleOf h).sign, e]
  simp

def flip (x : X) (w : X → C) : X → C :=
  fun y => if σ.SameCycle x y then swap g b (w y) else w y

theorem flip_fixed {x : X} {w : X → C} (h : w ∘ σ = w) : flip σ g b x w ∘ σ = flip σ g b x w := by
  funext y
  simp [flip, show w (σ y) = w y from congrFun h y, sameCycle_apply_right]

theorem flip_twice (x : X) (w : X → C) : flip σ g b x (flip σ g b x w) = w := by
  funext y
  by_cases h : σ.SameCycle x y <;> simp [flip, h]

theorem flip_cnt {c : C} (hg : c ≠ g) (hb : c ≠ b) (x : X) (w : X → C) :
    cnt (flip σ g b x w) c = cnt w c := by
  unfold cnt
  congr 1
  exact filter_congr fun y _ => by
    by_cases h : σ.SameCycle x y
    · simp only [flip, ite_eq_left h]
      rw [← Equiv.apply_eq_iff_eq (swap g b) (x := w y) (y := c), swap_apply_of_ne_of_ne hg hb]
    · simp [flip,h]

theorem flip_add {x : X} {w : X → C} (hgb : g ≠ b) (h : w ∘ σ = w) (hx : w x = b) :
    cnt (flip σ g b x w) g = (orbit σ x).card + cnt w g ∧
    route σ (mask g (flip σ g b x w)) = σ.cycleOf x * route σ (mask g w) := by
  have hc : ∀ y, σ.SameCycle x y → w y = b := fun _ hy => (fixed_col σ h hy).trans hx
  have hmask : ∀ y, mask g (flip σ g b x w) y ↔ σ.SameCycle x y ∨ mask g w y := by
    intro y
    by_cases hy : σ.SameCycle x y
    · simp [mask,flip,hy,hc y hy]
    · simp [mask,flip,hy]
  constructor
  · have e : (univ.filter fun y => flip σ g b x w y = g) = orbit σ x ∪ (univ.filter fun y => w y = g) := by
      ext y
      simp only [mem_filter,mem_union,mem_univ,true_and,mem_orbit]
      exact hmask y
    have hd : Disjoint (orbit σ x) (univ.filter fun y => w y = g) :=
      disjoint_left.mpr fun y hy hz => hgb (((mem_filter.mp hz).2).symm.trans (hc y ((mem_orbit _ _ _).mp hy)))
    unfold cnt
    rw [e,card_union_of_disjoint hd]
  · have hs {u : X → C} (hh : u ∘ σ = u) : mask g u ∘ σ = mask g u :=
      congrArg (mask g) hh
    ext y
    rw [route_loop _ _ (hs (flip_fixed σ g b h)) _,Perm.mul_apply,route_loop _ _ (hs h) _,cycleOf_apply]
    by_cases hy : σ.SameCycle x y
    · have hm : ¬ mask g w y := by simp [mask,hc y hy,hgb.symm]
      simp [hm,hy,hmask]
    · split_ifs <;> simp_all only [sameCycle_apply_right,not_false_eq_true,or_false,false_or,true_or,or_true]

theorem flip_neg {x : X} {w : X → C} (hgb : g ≠ b) (h : w ∘ σ = w)
    (hx : w x = g ∨ w x = b) : sgn σ g (flip σ g b x w) = -sgn σ g w := by
  have hh {u : X → C} (hu : u ∘ σ = u) (hx' : u x = b) :
      sgn σ g (flip σ g b x u) = -sgn σ g u := by
    obtain ⟨hc,he⟩ := flip_add σ g b hgb hu hx'
    simp only [sgn,phase,hc,he,Perm.sign_mul, Units.val_mul, Int.cast_mul, sign_cycle, pow_add]
    have hsq : (-1:ℝ)^(orbit σ x).card * (-1:ℝ)^(orbit σ x).card = 1 := by
      rw [← mul_pow]; simp
    linear_combination - (-1:ℝ)^(cnt u g) * ((Perm.sign (route σ (mask g u)) : ℤ) : ℝ) * hsq
  rcases hx with hx|hx
  · have := hh (flip_fixed σ g b (x:=x) h) (by simp [flip,SameCycle.rfl,hx])
    rw [flip_twice] at this
    linarith
  exact hh h hx
end Cooling
end

noncomputable section
namespace Cooling
open Equiv Equiv.Perm Finset Function
open scoped Classical
variable {X C : Type} [Fintype X] [DecidableEq X] [DecidableEq C] [Fintype C]
variable (σ : Perm X) (g b : C)

def moving (A : X → Prop) (w : X → C) (x : X) :=
  A x ∧ (w x = g ∨ w x = b)

theorem moving_stable (A : X → Prop) (x : X) (w : X → C) :
    moving g b A (flip σ g b x w) = moving g b A w := by
  funext y
  by_cases hy : σ.SameCycle x y
  · simp only [moving,flip,ite_eq_left hy]
    by_cases h : w y = g
    · simp [h]
    by_cases ht : w y = b
    · simp [ht]
    simp [swap_apply_of_ne_of_ne h ht]
  · simp [moving,flip,hy]

theorem cancel_sweep (hgb : g ≠ b) (A : X → Prop) (P : (X → C) → Prop) [DecidablePred P]
    (hP : ∀ w, w ∘ σ = w → P w → ∀ x, A x → P (flip σ g b x w)) :
    (∑ w ∈ univ.filter (fun w : X → C => w ∘ σ = w ∧ P w), sgn σ g w) =
      ∑ w ∈ univ.filter (fun w : X → C => w ∘ σ = w ∧ P w ∧ ¬ ∃ x, moving g b A w x), sgn σ g w := by
  let S := univ.filter fun w : X → C => w ∘ σ = w ∧ P w
  let B := S.filter fun w => ∃ x, moving g b A w x
  let T := S.filter fun w => ¬ ∃ x, moving g b A w x
  have hh : T = univ.filter (fun w : X → C => w ∘ σ = w ∧ P w ∧ ¬ ∃ x, moving g b A w x) := by
    ext w
    simp [S,T,and_assoc]
  rw [← hh]
  change (∑ w ∈ S, _) = _
  rw [← sum_filter_add_sum_filter_not S (fun w => ∃ x, moving g b A w x)]
  suffices (∑ w ∈ B, sgn σ g w) = 0 by rw [this,zero_add]
  have ex : ∀ w ∈ B, ∃ x, moving g b A w x := fun _ hw => (mem_filter.mp hw).2
  let pick (w : X → C) (hw : w ∈ B) := Classical.choose (ex w hw)
  let f (w : X → C) (hw : w ∈ B) := flip σ g b (pick w hw) w
  have hf : ∀ w (hw : w ∈ B), f w hw ∈ B := by
    intro w hw
    obtain ⟨hs,hex⟩ := mem_filter.mp hw
    obtain ⟨hfix,hP'⟩ := (mem_filter.mp hs).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, flip_fixed _ _ _ hfix,
      hP _ hfix hP' _ (Classical.choose_spec (ex w hw)).1⟩, by
        unfold f; simpa only [moving_stable] using hex⟩
  have hneg : ∀ w (hw : w ∈ B), sgn σ g (f w hw) = -sgn σ g w :=
    fun w hw => flip_neg _ _ _ hgb (mem_filter.mp (mem_filter.mp hw).1).2.1
      (Classical.choose_spec (ex w hw)).2
  refine sum_involution f (fun w hw => by rw [hneg w hw];ring) ?_ hf ?_
  · intro w hw hn he
    have h := hneg w hw
    rw [he] at h
    exact hn (by linarith)
  · intro w hw
    have he : pick (f w hw) (hf w hw) = pick w hw := by
      unfold pick
      generalize_proofs p q
      have hc : moving g b A (f w hw) = moving g b A w := moving_stable _ _ _ _ _ _
      exact (show ∀ (a b : X → Prop), a = b → ∀ (p : ∃ x, a x) (q : ∃ x, b x), Classical.choose p = Classical.choose q from by intro a b h; subst b; intros; rfl) _ _ hc _ _
    change flip σ g b (pick (f w hw) (hf w hw)) (f w hw) = _
    rw [he]; exact flip_twice _ _ _ _ _

variable (r : C)
def merge (w : X → C) (x : X) := if w x = g ∨ w x = b then r else w x

theorem merge_flip (x : X) (w : X → C) : merge g b r (flip σ g b x w) = merge g b r w := by
  funext y
  by_cases hy : σ.SameCycle x y
  · by_cases h : w y = g
    · simp [merge,flip,hy,h]
    by_cases ht : w y = b
    · simp [merge,flip,hy,ht]
    simp [merge,flip,hy,swap_apply_of_ne_of_ne h ht]
  · simp [merge,flip,hy]

theorem merge_fixed {w : X → C} (h : w ∘ σ = w) : merge g b r w ∘ σ = merge g b r w := by
  funext y
  simp [merge, show w (σ y) = w y from congrFun h y]

theorem merge_other {c : C} (hg : c ≠ g) (hb : c ≠ b) (hr : c ≠ r) (w : X → C) :
    cnt (merge g b r w) c = cnt w c := by
  unfold cnt
  congr 1
  exact filter_congr fun y _ => by
    simp only [merge]
    split_ifs with h
    · rcases h with h|h <;> simp [h,hr.symm,hg.symm,hb.symm]
    rfl

theorem merge_sum (hgb : g ≠ b) (hgr : g ≠ r) (hbr : b ≠ r) (w : X → C) :
    cnt (merge g b r w) r = cnt w r + cnt w b + cnt w g := by
  suffices (∑ x, if merge g b r w x = r then 1 else 0) =
      (∑ x, if w x = r then 1 else 0) + (∑ x, if w x = b then 1 else 0) +
      (∑ x, if w x = g then 1 else 0) by
    simpa [← sum_filter,cnt] using this
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : w x = g
  · simp [merge,h,hgr,hgb]
  by_cases h' : w x = b
  · simp [merge,h',hbr,hgb.symm]
  simp [merge,h,h']

theorem merge_self (w : X → C) (h : cnt w g = 0) (k : cnt w b = 0) : merge g b r w = w := by
  funext x
  simp [merge,(cnt_zero w g).mp h x,(cnt_zero w b).mp k x]

def edge (n : C → ℕ) (i j : ℕ) (w : X → C) :=
  cnt (merge g b r w) = n ∧ cnt w r = i ∧ cnt w b = j

def mat (n : C → ℕ) (i j : ℕ) : ℝ :=
  ∑ w ∈ univ.filter (fun w : X → C => w ∘ σ = w ∧ edge g b r n i j w), sgn σ g w

def row (n : C → ℕ) (i : ℕ) (w : X → C) :=
  cnt (merge g b r w) = n ∧ cnt w r = i

theorem mat_row (n : C → ℕ) (i : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (Fintype.card X + 1), f j * mat σ g b r n i j) =
      ∑ w ∈ univ.filter (fun w : X → C => w ∘ σ = w ∧ row g b r n i w), f (cnt w b) * sgn σ g w := by
  simp only [mat,mul_sum,sum_filter]
  simp only [edge,row]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_eq_single_of_mem (cnt w b) (mem_range.mpr (Nat.lt_succ_of_le (cnt_le w b)))]
  · simp; congr 1
  · intro j _ hj
    simp [Ne.symm hj]

theorem mat_col (n : C → ℕ) (j : ℕ) :
    (∑ i ∈ range (Fintype.card X + 1), mat σ g b r n i j) =
      ∑ w ∈ univ.filter (fun w : X → C => w ∘ σ = w ∧ cnt (merge g b r w) = n ∧ cnt w b = j), sgn σ g w := by
  simp only [mat,sum_filter]
  simp only [edge]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_eq_single_of_mem (cnt w r) (mem_range.mpr (Nat.lt_succ_of_le (cnt_le w r)))]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]

theorem mat_zero (hgb : g ≠ b) (hgr : g ≠ r) (hbr : b ≠ r) (n : C → ℕ)
    {i j : ℕ} (h : n r < i + j) : mat σ g b r n i j = 0 := by
  apply sum_eq_zero
  intro w hw
  obtain ⟨hn,hi,hj⟩ := (mem_filter.mp hw).2.2
  have := merge_sum g b r hgb hgr hbr w
  rw [hn,hi,hj] at this
  omega

def plain (n : C → ℕ) : ℝ :=
  ∑ _w ∈ univ.filter (fun w : X → C => w ∘ σ = w ∧ cnt w = n), (1:ℝ)

theorem row_sum (hgb : g ≠ b) (hgr : g ≠ r) (hbr : b ≠ r) (n : C → ℕ)
    (hg : n g = 0) (hb : n b = 0) (i : ℕ) :
    (∑ j ∈ range (Fintype.card X + 1), mat σ g b r n i j) =
      if n r = i then plain σ n else 0 := by
  have h := mat_row σ g b r n i (fun _ => 1)
  simp only [one_mul] at h
  rw [h,cancel_sweep σ g b hgb (fun _ => True) (row g b r n i) (by
    intro w hw hp x _
    unfold row at *
    rw [merge_flip,flip_cnt _ _ _ hgr.symm hbr.symm]
    exact hp)]
  have hf : ∀ w : X → C, (row g b r n i w ∧ ¬ ∃ x, moving g b (fun _ => True) w x) ↔
      cnt w = n ∧ n r = i := by
    intro w
    constructor
    · rintro ⟨⟨hp,hi⟩,hn⟩
      have h1 := (cnt_zero w g).mpr fun x hx => hn ⟨x,trivial, Or.inl hx⟩
      have h2 := (cnt_zero w b).mpr fun x hx => hn ⟨x,trivial, Or.inr hx⟩
      rw [merge_self _ _ _ _ h1 h2] at hp
      exact ⟨hp,hp ▸ hi⟩
    · rintro ⟨hp,hi⟩
      have h1 : cnt w g = 0 := by rw [hp,hg]
      have h2 : cnt w b = 0 := by rw [hp,hb]
      exact ⟨⟨by rw [merge_self _ _ _ _ h1 h2,hp],by rw [hp,hi]⟩,
        fun ⟨x,_,hx⟩ => hx.elim ((cnt_zero w g).mp h1 x) ((cnt_zero w b).mp h2 x)⟩
  by_cases hi : n r = i
  · rw [ite_eq_left hi]
    simp only [plain,sum_filter,hf,hi,and_true]
    refine sum_congr rfl fun w _ => ?_
    split_ifs with hw
    · exact sgn_empty _ _ _ ((cnt_zero w g).mp (by rw [hw.2,hg]))
    rfl
  · simp only [sum_filter,hf]
    simp [hi]

theorem col_sum (hgr : g ≠ r) (hbg : b ≠ g) (hbr : b ≠ r) (n : C → ℕ)
    {j : ℕ} (hj : j < n r) :
    (∑ i ∈ range (Fintype.card X + 1), mat σ g b r n i j) = 0 := by
  let P := fun w : X → C => cnt (merge g b r w) = n ∧ cnt w b = j
  rw [mat_col, cancel_sweep σ g r hgr (fun _ => True) P (by
    intro w hw hp x _
    have he : merge g b r (flip σ g r x w) = merge g b r w := by
      funext y
      by_cases hy : σ.SameCycle x y
      · by_cases h : w y = g
        · simp [merge,flip,hy,h]
        by_cases h' : w y = r
        · simp [merge,flip,hy,h']
        simp [merge,flip,hy,swap_apply_of_ne_of_ne h h']
      simp [merge,flip,hy]
    unfold P at *
    rw [he,flip_cnt _ _ _ hbg hbr]
    exact hp)]
  refine sum_eq_zero fun w hw => ?_
  obtain ⟨_,⟨hn,hj'⟩,hm⟩ := (mem_filter.mp hw).2
  have h1 := (cnt_zero w g).mpr fun x hx => hm ⟨x,trivial, Or.inl hx⟩
  have h2 := (cnt_zero w r).mpr fun x hx => hm ⟨x,trivial, Or.inr hx⟩
  have := merge_sum g b r hbg.symm hgr hbr w
  rw [hn,h1,h2,hj'] at this
  omega
end Cooling
end

noncomputable section
namespace Cooling
open Equiv Equiv.Perm Finset Function
open scoped Classical
variable {X C : Type} [Fintype X] [DecidableEq X] [DecidableEq C] [Fintype C]
variable (σ : Perm X) (g b r : C)

def rooted (n : C → ℕ) (j : ℕ) : ℝ :=
  ∑ x : X, ∑ _w ∈ univ.filter (fun w : X → C =>
    w ∘ σ = w ∧ cnt w = n ∧ w x = r ∧ minimalPeriod σ x = j), (1:ℝ)

def paint (x : X) (w : X → C) : X → C := fun y => if σ.SameCycle x y then b else w y

theorem paint_fixed {w : X → C} {x : X} (h : w ∘ σ = w) : paint σ b x w ∘ σ = paint σ b x w := by
  funext y
  simp [paint,sameCycle_apply_right, show w (σ y) = w y from congrFun h y]

theorem mark (hgb : g ≠ b) (hgr : g ≠ r) (hbr : b ≠ r) (n : C → ℕ)
    (hg : n g = 0) (hb : n b = 0) (i j : ℕ) (hm : i+j = n r) (x : X) :
    (∑ w ∈ univ.filter (fun w : X → C => w ∘ σ = w ∧ row g b r n i w ∧ w x = b), sgn σ g w) =
    ∑ _w ∈ univ.filter (fun w : X → C =>
      w ∘ σ = w ∧ cnt w = n ∧ w x = r ∧ minimalPeriod σ x = j), (1:ℝ) := by
  let P := fun w : X → C => row g b r n i w ∧ w x = b
  let A := fun y => ¬ σ.SameCycle x y
  have hc : ∀ w : X → C, w ∘ σ = w → P w → ∀ z, A z → P (flip σ g b z w) := by
    rintro w _ ⟨⟨h1,h2⟩,hx⟩ z hz
    exact ⟨⟨by rw [merge_flip,h1], by rw [flip_cnt _ _ _ hgr.symm hbr.symm,h2]⟩,
      by rw [flip,ite_eq_right (mt SameCycle.symm hz),hx]⟩
  rw [cancel_sweep σ g b hgb A P hc]
  have hf {w : X → C} (hw : w ∘ σ = w) (hp : P w) (ha : ¬ ∃ y, moving g b A w y) :
      (∀ y, w y ≠ g) ∧ (∀ y, w y = b ↔ σ.SameCycle x y) := by
    constructor
    · intro y hy
      by_cases he : σ.SameCycle x y
      · exact hgb (hy.symm.trans ((fixed_col σ hw he).trans hp.2))
      exact ha ⟨y,he,Or.inl hy⟩
    · intro y
      exact ⟨fun hy => by_contra fun he => ha ⟨y,he,Or.inr hy⟩,
        fun he => (fixed_col σ hw he).trans hp.2⟩
  have cntb {w : X → C} (h : ∀ y, w y = b ↔ σ.SameCycle x y) : cnt w b = minimalPeriod σ x := by
    rw [← orbit_card]
    exact congrArg Finset.card (filter_congr fun y _ => h y)
  have hpaint {w : X → C} (hw : w ∘ σ = w) (he : cnt w = n) (hx : w x = r) :
      merge g b r (paint σ b x w) = w ∧
      (∀ y, paint σ b x w y ≠ g) ∧ (∀ y, paint σ b x w y = b ↔ σ.SameCycle x y) := by
    have ng := (cnt_zero w g).mp (by rw [he,hg])
    have nb := (cnt_zero w b).mp (by rw [he,hb])
    refine ⟨?_,?_,?_⟩
    · funext y
      by_cases hy : σ.SameCycle x y
      · simp [merge,paint,hy, fixed_col σ hw hy,hx]
      simp [merge,paint,hy,ng y,nb y]
    · intro y
      by_cases hy : σ.SameCycle x y <;> simp [paint,hgb.symm,ng y,hy]
    · intro y
      by_cases hy : σ.SameCycle x y <;> simp [paint,hy,nb y]
  refine sum_bij' (fun w _ => merge g b r w) (fun w _ => paint σ b x w) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨hfix,hp,ha⟩ := (mem_filter.mp hw).2
    obtain ⟨ng,nb⟩ := hf hfix hp ha
    refine mem_filter.mpr ⟨mem_univ _,merge_fixed _ _ _ _ hfix,hp.1.1,by simp [merge,hp.2],?_⟩
    have e := merge_sum g b r hgb hgr hbr w
    rw [hp.1.1,hp.1.2,(cnt_zero w g).mpr ng,cntb nb] at e
    omega
  · intro w hw
    obtain ⟨hfix,he,hx,hj⟩ := (mem_filter.mp hw).2
    obtain ⟨he',ng,nb⟩ := hpaint hfix he hx
    refine mem_filter.mpr ⟨mem_univ _,paint_fixed _ _ hfix,
      ⟨⟨by rw [he',he],?_⟩,(nb x).mpr SameCycle.rfl⟩,?_⟩
    · have e := merge_sum g b r hgb hgr hbr (paint σ b x w)
      rw [he',he,(cnt_zero _ _).mpr ng,cntb nb,hj] at e
      omega
    · rintro ⟨y,hy,h⟩
      exact h.elim (ng y) (fun h' => hy ((nb y).mp h'))
  · intro w hw
    obtain ⟨hfix,hp,ha⟩ := (mem_filter.mp hw).2
    obtain ⟨ng,nb⟩ := hf hfix hp ha
    funext y
    by_cases hy : σ.SameCycle x y
    · simp [paint,hy,(nb y).mpr hy]
    simp [paint,merge,hy,ng y,mt (nb y).mp hy]
  · intro w hw
    obtain ⟨hfix,he,hx,_⟩ := (mem_filter.mp hw).2
    exact (hpaint hfix he hx).1
  · intro w hw
    obtain ⟨hfix,hp,ha⟩ := (mem_filter.mp hw).2
    exact sgn_empty _ _ _ (hf hfix hp ha).1

theorem mat_weight (hgb : g ≠ b) (hgr : g ≠ r) (hbr : b ≠ r) (n : C → ℕ)
    (hg : n g = 0) (hb : n b = 0) (i j : ℕ) (hm : i+j = n r) :
    (∑ t ∈ range (Fintype.card X + 1), (t:ℝ) * mat σ g b r n i t) = rooted σ r n j := by
  rw [mat_row]
  have e (w : X → C) : (cnt w b:ℝ) = ∑ x, if w x = b then (1:ℝ) else 0 := by
    simp [cnt, ← sum_filter]
  simp only [e,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mark σ g b r hgb hgr hbr n hg hb i j hm x]
  rw [← sum_filter, filter_filter]
  congr 1
  exact filter_congr fun w _ => and_assoc
end Cooling
end

noncomputable section
namespace Cooling
open Equiv Equiv.Perm Finset Function
open scoped Classical

theorem triangular (f : ℕ → ℝ) (i j : ℕ) (D : ℕ) (hd : D ≤ i+1) (hdj : D ≤ j)
    (h : ∀ a, D ≤ a → f a = 0) :
    (∑ a ∈ range (i+1), ∑ t ∈ range j, f (i+j-(a+t))) =
    ∑ t ∈ range j, ((j:ℝ)-t)*f (j-t) := by
  rw [← sum_range_reflect (fun a => ∑ t ∈ range j, f (i+j-(a+t))) (i+1)]
  have e : ∀ u < i+1, ∀ t < j, i+j-(i+1-1-u+t) = j+u-t := by intros; omega
  rw [sum_congr rfl fun u hu => sum_congr rfl fun t ht =>
    congrArg f (e u (mem_range.mp hu) t (mem_range.mp ht))]
  have eq : ∀ t ∈ range j, (∑ u ∈ range (i+1), f (j+u-t)) =
      ∑ v ∈ range (t+1), f (j-v) := by
    intro t ht
    rw [← sum_range_reflect (fun v => f (j-v)) (t+1)]
    have ht' := mem_range.mp ht
    refine sum_congr_of_eq_on_inter ?_ ?_ ?_
    · intro u hu hu'
      apply h; simp only [mem_range] at hu hu'; omega
    · intro u hu hu'
      apply h; simp only [mem_range] at hu hu'; omega
    · intro u hu hu'
      simp only [mem_range] at hu hu'
      congr 1; omega
  rw [sum_comm, sum_congr rfl eq]
  have hs : ∀ t ∈ range j, (∑ v ∈ range (t+1), f (j-v)) =
      ∑ v ∈ range j, if v ≤ t then f (j-v) else 0 := by
    intro t ht
    rw [← sum_filter]
    congr 1
    ext v
    simp only [mem_filter,mem_range] at *
    omega
  rw [sum_congr rfl hs, sum_comm]
  refine sum_congr rfl fun v hv => ?_
  have h' : ((range j).filter fun t => v ≤ t) = Ico v j := by
    ext t;simp [and_comm]
  rw [← sum_filter,h',sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub (mem_range.mp hv).le]

theorem rect_id {V i j : ℕ} {A : ℕ → ℕ → ℝ} {Y Z : ℝ} (hj : 1 ≤ j)
    (hv : i+j ≤ V) (hz : ∀ a b, i+j < a+b → A a b = 0)
    (hr : ∀ a, (∑ b ∈ range (V+1), A a b) = if i+j=a then Z else 0)
    (hc : ∀ b < j, (∑ a ∈ range (V+1), A a b) = 0)
    (hw : (∑ b ∈ range (V+1), (b:ℝ)*A i b) = Y) :
    (∑ a ∈ range (i+1), ∑ b ∈ range j, A a b) = -Z ∧
      (∑ b ∈ range j, ((j:ℝ)-b)*A i b) = -Y := by
  constructor
  · have hs : (∑ a ∈ range (V+1), ∑ b ∈ range j, A a b) = 0 := by
      rw [sum_comm]; exact sum_eq_zero fun b hb => hc b (mem_range.mp hb)
    have he : (∑ a ∈ Ico (i+1) (V+1), ∑ b ∈ range j, A a b) = Z := by
      have e : ∀ a ∈ Ico (i+1) (V+1), (∑ b ∈ range j, A a b) = if i+j=a then Z else 0 := by
        intro a ha
        rw [← hr a]
        refine sum_subset (range_mono (by omega)) ?_
        intro b _ hb
        apply hz
        simp only [mem_range,mem_Ico] at *;omega
      rw [sum_congr rfl e, sum_ite_eq, ite_eq_left (mem_Ico.mpr (by omega))]
    rw [← sum_range_add_sum_Ico _ (show i+1 ≤ V+1 by omega),he] at hs
    exact eq_neg_of_add_eq_zero_left hs
  · have hs : (∑ b ∈ range j, ((j:ℝ)-b)*A i b) =
        ∑ b ∈ range (V+1), ((j:ℝ)-b)*A i b := by
      refine sum_subset (range_mono (by omega)) ?_
      intro b _ hb
      by_cases he : j=b
      · simp [he]
      rw [hz i b (by simp only [mem_range] at hb; omega),mul_zero]
    rw [hs,show (∑ b ∈ range (V+1), ((j:ℝ)-b)*A i b) =
      (j:ℝ)*(∑ b ∈ range (V+1), A i b) - ∑ b ∈ range (V+1), (b:ℝ)*A i b by
        simp only [sub_mul,sum_sub_distrib,mul_sum],hr i,ite_eq_right (by omega),hw,mul_zero,zero_sub]

theorem rect_estimate {V i j D : ℕ} {A : ℕ → ℕ → ℝ} {Y Z E : ℝ}
    (hE : 0 ≤ E) (hi : 2*D ≤ i) (hj : 2*D ≤ j) (hv : i+j ≤ V)
    (ha : (∑ a ∈ range (i+1), ∑ b ∈ range j, A a b) = -Z)
    (hb : (∑ b ∈ range j, ((j:ℝ)-b)*A i b) = -Y)
    (ht : ∀ a b, a+b+D ≤ i+j → |A a b| ≤ E)
    (hp : ∀ a b u, D ≤ a → D ≤ b → a+b+u ≤ i+j →
      |A a (b+u) - A (a+u) b| ≤ E) :
    |Y-Z| ≤ 2*((V:ℝ)+1)^2*E := by
  let f := fun d => if d<D then A i (j-d) else 0
  have he : ∀ a ≤ i, ∀ b < j, |A a b - f (i+j-(a+b))| ≤ E := by
    intro a h1 b h2
    dsimp [f]
    split_ifs with hd
    · have h : i+j-(a+b) ≤ j := by omega
      convert hp a (j-(i+j-(a+b))) (i-a) (by omega) (by omega) (by omega) using 3
      · congr 1;omega
      congr 1;omega
    rw [sub_zero]
    exact ht _ _ (by omega)
  let B := ∑ a ∈ range (i+1), ∑ b ∈ range j, f (i+j-(a+b))
  have hr : |(-Z)-B| ≤ ((V:ℝ)+1)^2*E := by
    rw [← ha]
    unfold B
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _a ∈ range (i+1), ∑ _b ∈ range j, E := by
              refine sum_le_sum fun a ha => ?_
              rw [← sum_sub_distrib]
              exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b hb =>
                he a (Nat.le_of_lt_succ (mem_range.mp ha)) b (mem_range.mp hb))
         _ ≤ _ := by
              simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one, sq, mul_assoc]
              gcongr <;> first | omega | exact (Nat.cast_le.mpr (show j ≤ V by omega)).trans (by linarith)
  have hw : |(-Y)-B| ≤ ((V:ℝ)+1)^2*E := by
    rw [← hb]
    unfold B
    rw [triangular f i j D (by omega) (by omega) (fun d hd => ite_eq_right (not_lt_of_ge hd)),←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _b ∈ range j, ((V:ℝ)+1)*E := by
              refine sum_le_sum fun b hb => ?_
              rw [← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hb).le))]
              have h := he i le_rfl b (mem_range.mp hb)
              rw [show i+j-(i+b)=j-b by omega] at h
              gcongr
              · have : (j:ℝ) ≤ V := by exact_mod_cast (show j ≤ V by omega)
                linarith [Nat.cast_nonneg (α:=ℝ) b]
         _ ≤ _ := by
              simp only [sum_const,card_range,nsmul_eq_mul,sq,mul_assoc]
              gcongr; exact (Nat.cast_le.mpr (show j ≤ V by omega)).trans (by linarith)
  rw [abs_le] at hw hr ⊢
  constructor <;> linarith
end Cooling
end
