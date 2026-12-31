import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Bounds
import Conjectures.ArxivProblems.PrefixBoxPiercingObstruction.PartA

section
namespace SmallWitness
open Finset PairWitness
open scoped Classical
noncomputable section

variable {p t j r : ℕ}

abbrev Sites (t p : ℕ) := Fin t × Fin p
abbrev Holes (t j : ℕ) := ↥(powersetCard j (univ : Finset (Fin t)))
abbrev Code (t p : ℕ) := Fin t → Fin p
abbrev Entry (t j p : ℕ) := Holes t j × Code t p

def penalty (j : ℕ) := (2*j+2)^(4*j+2)

lemma penalty_pos (j : ℕ) : 0 < penalty j := by unfold penalty; positivity

lemma holes_size (D : Holes t j) : D.val.card = j :=
  (mem_powersetCard.mp D.property).2

lemma holes_count : Fintype.card (Holes t j) ≤ t^j := by
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
  exact Nat.choose_le_pow _ _

def strip (W : Finset (Sites t p)) (i : Fin t) :=
  marks fun a => (i,a) ∈ W

lemma strip_sum (W : Finset (Sites t p)) : ∑ i, (strip W i).card = W.card := by
  have q := qty_curry (fun i a => (i,a) ∈ W)
  have eq : marks (fun z : Sites t p => (z.1,z.2) ∈ W) = W := by ext; simp
  unfold qty at q
  rw [eq] at q
  exact q.symm

lemma choose_holes (hj : j ≤ t) (W : Finset (Sites t p)) (cost : 2*W.card ≤ (2*j+1)*p) :
    ∃ D : Holes t j, ∀ i ∉ D.val, p ≤ (2*j+2)*(p-(strip W i).card) := by
  let f (i : Fin t) := (strip W i).card
  let H := marks fun i => (2*j+1)*p < (2*j+2)*f i
  have thin : H.card ≤ j := by
    by_contra! high
    have big := sum_lt_sum_of_nonempty (f:=fun _ => (2*j+1)*p)
      (g:=fun i => (2*j+2)*f i) (card_pos.mp (show 0 < H.card by omega))
      (fun _ hi => by simpa [H] using hi)
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] at big
    have sub : ∑ i ∈ H, f i ≤ W.card := by
      rw [← strip_sum W]
      exact sum_le_sum_of_subset (subset_univ _)
    apply big.not_ge
    calc
      _ ≤ (2*j+2)*W.card := Nat.mul_le_mul_left _ sub
      _ = (j+1)*(2*W.card) := by ring
      _ ≤ (j+1)*((2*j+1)*p) := Nat.mul_le_mul_left _ cost
      _ ≤ _ := Nat.mul_le_mul_right _ high
  have enough : j ≤ (univ : Finset (Fin t)).card := by simpa
  obtain ⟨D,sub,all,sz⟩ := exists_subsuperset_card_eq (subset_univ _) thin enough
  refine ⟨⟨D,mem_powersetCard.mpr ⟨all,sz⟩⟩,fun i out => ?_⟩
  have q : (2*j+2)*(strip W i).card ≤ (2*j+1)*p :=
    le_of_not_gt fun large => out (sub (mem_marks.mpr large))
  rw [Nat.mul_sub]
  have eq : (2*j+2)*p=(2*j+1)*p+p := by ring
  omega

def row (a : Entry t j p) :=
  marks fun z : Sites t p => z.1 ∉ a.1.val ∧ a.2 z.1 = z.2

def free (D : Holes t j) (W : Finset (Sites t p)) (i : Fin t) :=
  if i ∈ D.val then (∅ : Finset (Fin p)) else strip W i

lemma plenty_of_codes (hp : 0 < p) (hj : j ≤ t)
    (W : Finset (Sites t p)) (cost : 2*W.card ≤ (2*j+1)*p) :
    ∃ D : Holes t j, Fintype.card (Code t p) ≤ penalty j *
      qty (fun f : Code t p => ¬Meets W (row (D,f))) := by
  obtain ⟨D,bd⟩ := choose_holes hj W cost
  refine ⟨D,?_⟩
  let g (i) := (free D W i).card
  have lo (i) : p ≤ (2*j+2)*(p-g i) := by
    by_cases hi : i ∈ D.val
    · simp only [g,free,ite_eq_left hi,card_empty,Nat.sub_zero]
      exact Nat.le_mul_of_pos_left _ (by omega)
    · simpa [g,free,hi] using bd i hi
  have total : ∑ i, g i ≤ W.card := by
    rw [← strip_sum]
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ D.val <;> simp [g,free,hi]
  have sum : 4*∑ i, g i ≤ (4*j+2)*p := by
    rw [show (4*j+2)*p = 2*((2*j+1)*p) by ring]
    omega
  have good := product_bound hp (show 2 ≤ 2*j+2 by omega) g lo sum
  let A (i) := (free D W i)ᶜ
  have ok : Fintype.piFinset A ⊆ marks (fun f : Code t p => ¬Meets W (row (D,f))) := by
    intro f hf
    apply mem_marks.mpr
    rintro ⟨⟨i,a⟩,hw,ha⟩
    have z : i ∉ D.val ∧ f i = a := by simpa [row] using ha
    have miss : f i ∉ free D W i := mem_compl.mp (Fintype.mem_piFinset.mp hf i)
    exact miss (by simp [free,z.1,z.2,strip,hw])
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  apply good.trans
  apply Nat.mul_le_mul_left
  apply le_trans _ (card_le_card ok)
  rw [Fintype.card_piFinset]
  simp [A,g,card_compl]

end
end SmallWitness
end

section
namespace ThresholdWitness
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {A B Y I : Type*} {n r : ℕ}

lemma projected [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] [Fintype Y]
    (P : (B → Y) → Prop) (e : B → A) (inj : Function.Injective e) :
    Fintype.card (B → Y) * qty (fun f : A → Y => P (f ∘ e)) =
      Fintype.card (A → Y) * qty P := by
  let swap : ((A → Y) × (B → Y)) → ((A → Y) × (B → Y)) :=
    fun t => (Function.extend e t.2 t.1,t.1 ∘ e)
  have inv : Function.Involutive swap := by
    intro t
    apply Prod.ext
    · funext a
      by_cases h : ∃ b, e b = a
      · obtain ⟨b,rfl⟩ := h
        exact inj.extend_apply (t.1 ∘ e) _ b
      simp only [swap,Function.extend_apply' _ _ _ h]
    funext b
    exact inj.extend_apply t.2 t.1 b
  have z := qty_equiv (inv.toPerm swap) (fun t => P t.2)
  change qty (fun t : (A → Y) × (B → Y) => P (t.1 ∘ e)) = qty (fun t : (A → Y) × (B → Y) => P t.2) at z
  rw [qty_curry (fun f : A → Y => fun _ : B → Y => P (f ∘ e)),qty_curry
    (fun _ : A → Y => fun g : B → Y => P g),qty_swap (fun f : A → Y => fun _ : B → Y => P (f ∘ e))] at z
  simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] using z

def group_bad (R : I → A → Prop) (S : Holes n r) (f : Fin n → A) :=
  ∃ i, ∀ p ∈ S.val, R i (f p)

def slot (S : Holes n r) (i : Fin r) : Fin n :=
  ((equivFinOfCardEq (holes_size S)).symm i).val

lemma slot_inj (S : Holes n r) : Function.Injective (slot S) := by
  intro i j h
  exact (equivFinOfCardEq (holes_size S)).symm.injective (Subtype.ext h)

lemma slot_mem (S : Holes n r) (i : Fin r) : slot S i ∈ S.val :=
  ((equivFinOfCardEq (holes_size S)).symm i).property

lemma slot_onto (S : Holes n r) (u : Fin n) (h : u ∈ S.val) :
    ∃ i, slot S i = u := by
  refine ⟨equivFinOfCardEq (holes_size S) ⟨u,h⟩,?_⟩
  simp [slot]

lemma slot_count [Fintype Y] [Nonempty Y] {L D : ℕ}
    (R : I → A → Prop) (S : Holes n r) (f : Y → A)
    (small : L * qty (fun z : Fin r → Y => joint R r (f ∘ z)) ≤ D*Fintype.card (Fin r → Y)) :
    L*qty (fun z : Fin n → Y => group_bad R S (f ∘ z)) ≤ D*Fintype.card (Fin n → Y) := by
  let P (z : Fin r → Y) := joint R r (f ∘ z)
  have eq : qty (fun z : Fin n → Y => group_bad R S (f ∘ z)) =
      qty (fun z : Fin n → Y => P (z ∘ slot S)) := by
    apply qty_congr
    intro z
    constructor
    · rintro ⟨i,all⟩
      exact ⟨i,fun p => all _ (slot_mem S p)⟩
    rintro ⟨i,all⟩
    refine ⟨i,fun p hp => ?_⟩
    obtain ⟨q,rfl⟩ := slot_onto S p hp
    exact all q
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=Fin r → Y))
  rw [eq,mul_left_comm,projected P _ (slot_inj S),mul_left_comm L]
  exact (Nat.mul_le_mul_left (Fintype.card (Fin n → Y)) small).trans_eq (by ring)

end
end ThresholdWitness
end

section
namespace ThresholdWitness
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {A I Y : Type*} {j w r L D : ℕ} (R : I → A → Prop)

lemma alter (hr : 0 < r) (g : Fin (j+w) → A)
    (few : qty (fun S : Holes (j+w) r => group_bad R S g) ≤ w) :
    Many R j r := by
  let bad := marks (fun S : Holes (j+w) r => group_bad R S g)
  let pick (S : Holes (j+w) r) := slot S ⟨0,hr⟩
  let del := bad.image pick
  have cap : del.card ≤ w := card_image_le.trans few
  have rem : j ≤ ((univ : Finset (Fin (j+w))) \ del).card := by
    refine le_trans ?_ (le_card_sdiff _ _)
    rw [card_fin]
    omega
  obtain ⟨U,sub,sz⟩ := exists_subset_card_eq rem
  let W : Holes (j+w) j := ⟨U,mem_powersetCard.mpr ⟨subset_univ _,sz⟩⟩
  refine ⟨g ∘ slot W,fun i => ?_⟩
  by_contra! fail
  obtain ⟨P,all,card⟩ := exists_subset_card_eq fail
  have cp : (P.image (slot W)).card = r := (card_image_of_injective _ (slot_inj W)).trans card
  let Q : Holes (j+w) r := ⟨P.image (slot W),mem_powersetCard.mpr ⟨subset_univ _,cp⟩⟩
  have seen : Q ∈ bad := by
    refine mem_marks.mpr ⟨i,?_⟩
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact (mem_marks (p:=fun p => R i ((g ∘ slot W) p))).mp (all ht)
  have chosen : pick Q ∈ del := mem_image_of_mem _ seen
  have hq : pick Q ∈ P.image (slot W) := slot_mem Q _
  obtain ⟨p,_,eq⟩ := mem_image.mp hq
  exact (mem_sdiff.mp (sub (show pick Q ∈ U by rw [← eq]; exact slot_mem W p))).2 chosen

lemma rare_count [Fintype Y] [Nonempty Y] (f : Y → A) (hr : 0 < r)
    (small : L * qty (fun z : Fin r → Y => joint R r (f ∘ z)) ≤ D*Fintype.card (Fin r → Y))
    (gap : D*Nat.choose (j+w) r < (w+1)*L) : Many R j r := by
  let N := Fin (j+w) → Y
  let P (S : Holes (j+w) r) (z : N) := group_bad R S (f ∘ z)
  by_contra fail
  have large (z : N) : w+1 ≤ qty (fun S => P S z) := by
    exact Nat.lt_of_not_ge fun h => fail (alter R hr (f ∘ z) h)
  have many := sum_le_sum (s:=univ) (fun z _ => large z)
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,← qty_swap P] at many
  have once (S : Holes (j+w) r) : L*qty (P S) ≤ D*Fintype.card N := slot_count R S f small
  have total := sum_le_sum (s:=univ) (fun S _ => once S)
  rw [← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_coe,
    card_powersetCard,card_fin] at total
  have bad := (Nat.mul_le_mul_left L many).trans total
  exact (Nat.mul_lt_mul_of_pos_right gap (Fintype.card_pos (α:=N))).not_ge
    ((by ring : (w+1)*L*Fintype.card N = L*(Fintype.card N*(w+1))).trans_le
      (bad.trans_eq (by ring)))

end
end ThresholdWitness
end

section
namespace ThresholdWitness
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

universe u
variable {I : Type u} {A : Type*} [Fintype I] (R : I → A → Prop) {j w l u r T F : ℕ}

lemma hard_many (few : Forward R r l r T) (hr : 0 < r) (hl : 1 < l) (gap : 2*T*Nat.choose (j+w) r < (w+1)*l^r)
    (fail : ¬Many R j r) :
    heavy (fun a i => i ∈ missesOf R a) (2*(4*(r*l))) := by
  by_contra low
  let h := Fintype.card I+1
  have ph : 0 < h := Nat.succ_pos _
  have pc : 0 < 4*(r*l) := by positivity
  have cnt : Fintype.card I ≤ 2^h := (Nat.le_succ _).trans Nat.lt_two_pow_self.le
  obtain ⟨f,bd⟩ := few_rounds (missesOf R) pc cnt h low
  have light (i) : 2*(r*l)*qty (fun y => R i (f y)) ≤ Fintype.card (Fin (4*(r*l)*h)) := by
    have eq := qty_congr (fun y => (mem_marks (p:=fun a => R a (f y)) (y:=i)))
    rw [← eq,Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ (bd i)).trans_eq (by ring)
  let : Nonempty (Fin (4*(r*l)*h)) := ⟨⟨0,Nat.mul_pos pc ph⟩⟩
  exact fail (rare_count R f hr (fraction R f few hl light) gap)

theorem robust_many (hr : 0 < r) (hl : 1 < l) (hu : 1 < u)
    (rows : Forward R r l r T) (first : 2*T*Nat.choose (j+w) r < (w+1)*l^r)
    (cols : Backward R (32*(r*l)*u) (u/4) F) (second : 2*F < 2^(u/4))
    (localPass : LocalPass R (32*(r*l)*u)) : Many R j r := by
  obtain ⟨a,_⟩ := localPass ∅ (by simp)
  by_contra fail
  obtain ⟨weights,pos,high⟩ := hard_many R rows hr hl first fail
  have live : Nonempty I := by
    by_contra h
    exact fail ⟨fun _ => a,fun i => (h ⟨i⟩).elim⟩
  obtain ⟨i⟩ := live
  let : Nonempty (Tickets weights) := ⟨⟨i,⟨0,pos i⟩⟩⟩
  let f (x : Tickets weights) := x.1
  have mass (b) : Fintype.card (Tickets weights) ≤ 16*(r*l)*qty (fun x => R (f x) b) := by
    have eq := qty_congr (fun y : Tickets weights =>
      (mem_marks (p:=fun i => R i b) (y:=y.1)))
    unfold f
    rw [← eq,ticket_count,ticket_hit weights (fun i => i ∈ marks fun a => R a b)]
    exact (high b).trans (Nat.mul_le_mul_right _ (by omega))
  exact from_heavy R f (by positivity) hu cols second mass localPass

end
end ThresholdWitness
end

section
namespace ThresholdWitness
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

universe u
variable {I : Type u} {X A L : Type*} [LinearOrder L] {k d e j l r s : ℕ}
variable (E : I → Finset X) (x : A → Fin k → X)
variable (score : A → Finset (Fin k) → L) (q : I → L)

def pattern (i : I) (a : A) := marks fun p => x a p ∈ E i
def failed (i : I) (a : A) := score a (pattern E x i a) < q i

variable [Fintype I] [Fintype X]

lemma first_bound (vc : primal E ≤ d) :
    Forward (failed E x score q) j l r ((j*(l-1+1)*k+1)^d) := by
  intro z
  let W := Fin j × Option (Fin (l-1))
  let f (w : W × Fin k) := x (z w.1) w.2
  let R (i : I) (y : X) := y ∈ E i
  let g (i : I) := marks fun w => R i (f w)
  have cmp : (traces R f).card ≤ (j*(l-1+1)*k+1)^d := by
    have t := slots_bound R f vc
    unfold W at t
    rwa [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_option,
      Fintype.card_fin,Fintype.card_fin] at t
  apply le_trans _ cmp
  apply chain_count _ _ g _ (fun i => mem_traces.mpr ⟨i,rfl⟩)
  intro i h eq
  have same (p : W) : pattern E x i (z p) = pattern E x h (z p) := by
    ext b
    have c := congrArg (fun U => (p,b) ∈ U) eq
    simpa [pattern,g,R,f] using c
  rcases le_total (q i) (q h) with le|le
  · left
    intro p hp
    unfold failed at *
    rw [← same]
    exact hp.trans_le le
  right
  intro p hp
  unfold failed at *
  rw [same]
  exact hp.trans_le le

def ScoreBound (s : ℕ) :=
  ∀ (H : Type u) [Fintype H] (f : H → A) (W : Type) [Fintype W]
    (M : W → Finset (Fin k)) (c : W → L),
    (traces (fun h w => score (f h) (M w) < c w) id).card ≤ (Fintype.card W+1)^s

lemma second_bound (du : dual E ≤ e) (cost : ScoreBound.{u} score s) (m r : ℕ) :
    Backward (failed E x score q) m r ((2*m+1)^(e*k+s)) := by
  intro H inst f g
  let W := Fin m × Option Unit
  let R (y : X) (i : I) := y ∈ E i
  let V := traces R g
  let loc (h : H) (p : Fin k) : ↥V :=
    ⟨marks (fun z => R (x (f h) p) (g z)),mem_traces.mpr ⟨x (f h) p,rfl⟩⟩
  let M (v : Fin k → ↥V) (w : W) := marks fun p => w ∈ (v p).val
  let U (v : Fin k → ↥V) := traces (fun h w => score (f h) (M v w) < q (g w)) id
  have card : Fintype.card W = 2*m := by
    unfold W
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_unit,mul_comm]
  have size : (univ : Finset (Fin k → ↥V)).card ≤ (2*m+1)^(e*k) := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,pow_mul]
    have a := slots_bound R g du
    rw [card] at a
    exact Nat.pow_le_pow_left a k
  have sub : traces (fun h i => failed E x score q i (f h)) g ⊆ univ.biUnion U := by
    intro S hs
    obtain ⟨h,rfl⟩ := mem_traces.mp hs
    refine mem_biUnion.mpr ⟨loc h,mem_univ _,mem_traces.mpr ⟨h,?_⟩⟩
    have eq (w) : M (loc h) w = pattern E x (g w) (f h) := by
      ext p
      simp [pattern,M,loc,R]
    ext w
    simp [failed,eq]
  apply (basis_le _ _).trans
  apply (card_le_card sub).trans
  rw [pow_add]
  apply le_trans _ (Nat.mul_le_mul_right _ size)
  apply card_biUnion_le_card_mul
  intro v _
  have p := cost H f W (M v) (q ∘ g)
  rw [card] at p
  exact p

end
end ThresholdWitness
end

section
namespace ThresholdWitness
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

universe u
variable {I : Type u} {X A L : Type*} [LinearOrder L] {k d e j l r s h : ℕ}
variable [Fintype X] [Fintype I] (E : I → Finset X) (x : A → Fin k → X)
variable (score : A → Finset (Fin k) → L) (q : I → L)

def lengthBound (j l h z : ℕ) := 32*(j*l)*SmallWitness.rounds h z 1

theorem criterion (vc : primal E ≤ d) (du : dual E ≤ e)
    (cost : ScoreBound.{u} score s) (hj : 0 < j) (hl : 1 < l)
    (gap : 2*(j*l*k+1)^d < l^r)
    (fit : 256*(j*l)*(e*k+s+2)+1 ≤ 2^h)
    (good : LocalPass (failed E x score q) (lengthBound j l h (e*k+s))) :
    Many (failed E x score q) j r := by
  have first := first_bound (j:=j) (l:=l) (r:=r) E x score q vc
  rw [Nat.sub_add_cancel (show 1 ≤ l by omega)] at first
  have space : 256*(j*l)*((e*k+s)*1+2)+1 ≤ 2^h := by simpa
  have endgame := twice_below space
  rw [pow_one] at endgame
  exact robust _ hj hl (by unfold SmallWitness.rounds; omega) first gap
    (second_bound E x score q du cost _ _) endgame good

lemma fixed (g : Finset (Fin k) → L) : ScoreBound.{u} (fun _ : A => g) 0 := by
  intro H inst f W order M c
  rw [pow_zero]
  let F := marks fun w => g (M w) < c w
  have sub : traces (fun _ : H => fun w => g (M w) < c w) id ⊆ {F} := by
    intro B hB
    obtain ⟨z,rfl⟩ := mem_traces.mp hB
    exact mem_singleton_self _
  exact (card_le_card sub).trans (card_singleton _).le

def lack (b : I → ℕ) (i : I) (a : A) :=
  qty (fun p => x a p ∈ E i) < b i

theorem multicover (b : I → ℕ) (vc : primal E ≤ d) (du : dual E ≤ e)
    (hj : 0 < j) (hl : 1 < l) (gap : 2*(j*l*k+1)^d < l^r)
    (fit : 256*(j*l)*(e*k+2)+1 ≤ 2^h)
    (good : LocalPass (lack E x b) (lengthBound j l h (e*k))) :
    ∃ f : Fin j → A, ∀ i, qty (fun p => lack E x b i (f p)) < r :=
  criterion E x (fun _ => Finset.card) b vc du (fixed Finset.card) hj hl gap fit good

end
end ThresholdWitness
end

section
namespace ThresholdWitness
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {I A : Type*} {p r j w l h d e T : ℕ}

lemma frequent_label [DecidableEq A] (f : Fin j → A) (hr : 0 < r)
    (slots : (r-1)*(p-1) < j) (small : (univ.image f).card < p) :
    ∃ a, r ≤ qty (fun z => f z = a) := by
  by_contra! no
  let U := univ.image f
  have toU : ∀ z ∈ univ, f z ∈ U := fun z hz => mem_image_of_mem f hz
  have total : ∑ a ∈ U, qty (fun z => f z = a) = j := by
    have m := sum_fiberwise_of_maps_to toU (fun _ => (1:ℕ))
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_fin] at m
    apply Eq.trans _ m
    apply sum_congr rfl
    intro a _
    unfold qty
    congr 1
    ext z; simp
  have cap := sum_le_sum (s:=U) fun a _ =>
    (show qty (fun z => f z = a) ≤ r-1 by have := no a; omega)
  rw [total,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm] at cap
  exact slots.not_ge (cap.trans (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt small)))

def HasPQ (E : A → Finset I) (p r : ℕ) :=
  ∀ U : Finset A, U.card = p → ∃ i, r ≤ (U.filter fun a => i ∈ E a).card

variable (E : A → Finset I)

lemma on_positions (non : ∀ a, (E a).Nonempty) (pq : HasPQ E p r)
    (hr : 0 < r) (slots : (r-1)*(p-1) < j) :
    ¬Many (fun i a => i ∈ E a) j r := by
  rintro ⟨f,ok⟩
  by_cases size : p ≤ (univ.image f).card
  · obtain ⟨U,sub,sz⟩ := exists_subset_card_eq size
    obtain ⟨i,big⟩ := pq U sz
    apply (ok i).not_ge
    apply big.trans
    apply le_trans _ (card_image_le (f:=f) (s:=marks (fun z => i ∈ E (f z))))
    apply card_le_card
    intro a ha
    obtain ⟨h,hit⟩ := mem_filter.mp ha
    obtain ⟨z,_,rfl⟩ := mem_image.mp (sub h)
    exact mem_image_of_mem _ (mem_marks.mpr hit)
  obtain ⟨a,many⟩ := frequent_label f hr slots (Nat.lt_of_not_ge size)
  obtain ⟨i,hit⟩ := non a
  exact (ok i).not_ge (many.trans (qty_mono fun z eq => by rwa [eq]))

variable [Fintype A] [Fintype I]

theorem piercing (vc : primal E ≤ e) (non : ∀ a, (E a).Nonempty) (pq : HasPQ E p r)
    (hr : 0 < r) (slots : (r-1)*(p-1) < j) (hl : 1 < l)
    (few : Forward (fun i a => i ∈ E a) r l r T)
    (gap : 2*T*Nat.choose (j+w) r < (w+1)*l^r)
    (fit : 256*(r*l)*(e+2)+1 ≤ 2^h) :
    Hit E (lengthBound r l h e) := by
  let R (i : I) (a : A) := i ∈ E a
  let u := SmallWitness.rounds h e 1
  let m := 32*(r*l)*u
  have cols : Backward R m (u/4) ((2*m+1)^e) := by
    intro H inst f g
    apply le_trans (basis_le _ _)
    refine le_trans ?_ (show (traces (fun a i => i ∈ E a) g).card ≤ (2*m+1)^e from ?_)
    · apply card_le_card
      intro B hb
      obtain ⟨a,rfl⟩ := mem_traces.mp hb
      exact mem_traces.mpr ⟨f a,rfl⟩
    have lim := slots_bound _ g vc
    rwa [Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_unit,mul_comm m] at lim
  have second := twice_below (k:=1) (e:=e) (j:=r) (l:=l) (s:=h) (by simpa)
  rw [pow_one] at second
  by_contra no
  have good : LocalPass R m := by
    intro S hs
    by_contra! bad
    exact no ⟨S,hs,fun a => by obtain ⟨i,hb,hi⟩ := bad a; exact ⟨i,hb,hi⟩⟩
  exact on_positions E non pq hr slots (robust_many R hr hl (by unfold u SmallWitness.rounds; omega)
    few gap cols second good)

theorem piercing_vc (vc : primal E ≤ e) (du : dual E ≤ d)
    (non : ∀ a, (E a).Nonempty) (pq : HasPQ E p r) (hr : 0 < r)
    (slots : (r-1)*(p-1) < j) (hl : 1 < l)
    (gap : 2*(r*l+1)^d*Nat.choose (j+w) r < (w+1)*l^r)
    (fit : 256*(r*l)*(e+2)+1 ≤ 2^h) :
    Hit E (lengthBound r l h e) := by
  apply piercing E vc non pq hr slots hl _ gap fit
  intro z
  apply le_trans (basis_le _ _)
  have b := slots_bound _ z du
  rwa [Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_fin,
    Nat.sub_add_cancel (show 1 ≤ l by omega)] at b

end
end ThresholdWitness
end

section
namespace WordBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

open ThresholdWitness
variable {d s p m : ℕ} {B : Type*} [Fintype B] [Nonempty B] {c : Color d s}

def boxes (c : Color d s) (x : Word d s B) := marks fun y => ∃ v, wordAt c y v = x

lemma covers (hd : 0 < d) (good : faithful c) (x : Word d s B) :
    (boxes c x).Nonempty := by
  let y (z : Grid d s) := x (c z)
  exact ⟨y,mem_marks.mpr ⟨.inr ⟨0,hd⟩,(cell good y _ _).mpr (fun _ _ => rfl)⟩⟩

theorem intersect (hd : 0 < d) (hs : 0 < s) (good : faithful c)
    (enough : threshold d s (Fintype.card B) < p) :
    HasPQ (boxes (B:=B) c) p (d+s) := by
  intro U sz
  obtain ⟨f,y,inj,inU,pick⟩ := inject_roles hd hs good id U (enough.trans_eq sz.symm)
  have sub : univ.image f ⊆ U.filter (fun x => y ∈ boxes c x) := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨inU _,mem_marks.mpr ⟨v,pick v⟩⟩
  have count := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,role_count] at count
  refine ⟨y,?_⟩
  convert! count using 2
  congr 1

lemma at_most (y : Point d s B) :
    qty (fun x => y ∈ boxes c x) ≤ d+s := by
  have same : marks (fun x => y ∈ boxes c x) = univ.image (wordAt c y) := by
    ext x; simp [boxes]
  rw [qty,same]
  exact card_image_le.trans_eq (by rw [card_univ,role_count])

theorem cost (hit : Hit (boxes (B:=B) c) m) :
    Fintype.card B^len d s ≤ m*(d+s) := by
  obtain ⟨W,sz,all⟩ := hit
  let f (y : Point d s B) (x) := y ∈ boxes c x
  have h := qty_union (P:=fun _ : Word d s B => True) (T:=W) f
    (fun x _ => all x) (fun y _ => at_most y)
  simp only [qty,marks,filter_true,card_univ,Fintype.card_fun,Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ sz)

theorem example_family (hd : 0 < d) (hs : 0 < s)
    (enough : threshold d s (Fintype.card B) < p) :
    ∃ c : Color d s, faithful c ∧
      (∀ x : Word d s B, (boxes c x).Nonempty) ∧
      HasPQ (boxes (B:=B) c) p (d+s) ∧
      (∀ y : Point d s B, qty (fun x => y ∈ boxes c x) ≤ d+s) ∧
      ∀ m, Hit (boxes (B:=B) c) m → Fintype.card B^len d s ≤ m*(d+s) := by
  obtain ⟨c,ok⟩ := colors hd hs
  exact ⟨c,ok,covers hd ok,intersect hd hs ok enough,at_most,fun _ => cost⟩

theorem expand_inter {A Y : Type} (E : A → Finset Y) (p r : ℕ)
    (h : ThresholdWitness.HasPQ E p r) :
    ∀ U : Finset A, U.card = p → ∃ (y : Y) (S : Finset A),
      S ⊆ U ∧ r ≤ S.card ∧ ∀ x ∈ S, y ∈ E x := by
  intro U sz
  obtain ⟨y,hy⟩ := h U sz
  refine ⟨y, U.filter (fun x => y ∈ E x), Finset.filter_subset _ _, hy, ?_⟩
  intro x hx
  exact (Finset.mem_filter.mp hx).2

theorem expand_deg {A Y : Type} [Fintype A] (E : A → Finset Y) (r : ℕ)
    (h : ∀ y, PairWitness.qty (fun x => y ∈ E x) ≤ r) :
    ∀ (y : Y) (S : Finset A), (∀ x ∈ S, y ∈ E x) → S.card ≤ r := by
  intro y S inc
  apply le_trans _ (h y)
  unfold PairWitness.qty
  apply Finset.card_le_card
  intro x hx
  exact (PairWitness.mem_marks (p:=fun x => y ∈ E x) (y:=x)).mpr (inc x hx)

end
end WordBoxes
end

set_option maxHeartbeats 4000000 in
theorem Conjectures.ArxivProblems.PrefixBoxPiercingObstruction :
  (by
  classical
  exact ∀ (d s p : ℕ) (B : Type) [Fintype B] [Nonempty B], 0 < d → 0 < s →
    let L := s + (d-1)
    let G := Fin d × Fin L
    let V := Fin s ⊕ Fin d
    let b := Fintype.card B
    (d+s-1)*((d+s)*b^s) < p → p ≤ b^L →
    ∃ (h : V → Fin d → ℕ) (c : G → Fin L),
      let tiles := fun v => (Finset.univ : Finset G).filter (fun z => z.2.val < h v z.1)
      let E := fun (x : Fin L → B) => (Finset.univ : Finset (G → B)).filter
        (fun y => ∃ v : V, ∀ z ∈ tiles v, y z = x (c z))
      (∀ v i, h v i ≤ L) ∧ (∀ v, Set.InjOn c ↑(tiles v) ∧ (tiles v).image c = Finset.univ) ∧
      (∀ x, (E x).Nonempty) ∧
      (∀ U : Finset (Fin L → B), U.card = p → ∃ (y : G → B) (S : Finset (Fin L → B)),
        S ⊆ U ∧ d+s ≤ S.card ∧ ∀ x ∈ S, y ∈ E x) ∧
      (∀ (y : G → B) (S : Finset (Fin L → B)), (∀ x ∈ S, y ∈ E x) → S.card ≤ d+s) ∧
      ∀ W : Finset (G → B), (∀ x, ∃ y ∈ W, y ∈ E x) → b^L ≤ W.card*(d+s)) := by
  classical
  intro d s p B _ _ hd hs L G V b large _
  obtain ⟨c,good,non,inter,degree,cost⟩ :=
    WordBoxes.example_family (B:=B) (p:=p) hd hs large
  refine ⟨WordBoxes.lengths,c,?_⟩
  intro tiles E
  have ht : ∀ v, tiles v = WordBoxes.tiles (d:=d) (s:=s) v := by
    intro v
    ext z
    simp only [tiles,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (WordBoxes.in_tiles v z).symm
  have he : E = WordBoxes.boxes (B:=B) c := by
    funext x
    ext y
    simp only [E,Finset.mem_filter,Finset.mem_univ,true_and]
    refine Iff.trans ?_ (PairWitness.mem_marks (y:=y) (p:=fun w => ∃ v, WordBoxes.wordAt c w v = x)).symm
    apply exists_congr
    intro v
    rw [ht v]
    exact (WordBoxes.cell good y v x).symm
  rw [he]
  refine ⟨WordBoxes.lengths_le,?_,non,WordBoxes.expand_inter (WordBoxes.boxes (B:=B) c) p (d+s) inter,
    WordBoxes.expand_deg (WordBoxes.boxes (B:=B) c) (d+s) degree,?_⟩
  · intro v
    rw [ht v]
    exact good v
  · intro W hit
    exact cost W.card ⟨W,le_rfl,hit⟩
