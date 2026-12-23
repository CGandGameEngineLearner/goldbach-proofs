import Mathlib

/- Three-level lower bounds for pair maxima with one shared positive part.

Context for Model A, top ties and the two diagonal directions:
Jakob Paul Zimmermann, Max_Caterpillar, research/sN/best5/PROOFS.md,
Theorem A and k-search, revision f46e7c73ff56588649416d1edb09b60d10799fc4.
This is an independent proof. We compare the same alternating face difference
before and after a shift. This forces a signed graph obstruction for two
free gates and allows a shared rectified pair sum and a pair-linear remainder. -/

namespace PairFaces

open Finset

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Table (ι : Type) := Finset ι → ℝ

def diff (T : Finset ι) (f : Table ι) : ℝ :=
  ∑ A ∈ T.powerset, (-1 : ℝ)^#A * f (univ \ A)

def peak (S : Finset ι) : ℝ := if S = univ then 1 else 0

def bit (A S : Finset ι) : ℝ := if A ⊆ S then 1 else 0

def liftPos (f : Table ι) (S : Finset ι) := max (0:ℝ) (f S)

theorem diff_split (T : Finset ι) (f : Table ι) {i : ι} (h : i ∉ T) :
    diff (insert i T) f = diff T f -
      ∑ A ∈ T.powerset, (-1:ℝ)^#A * f ((univ \ A).erase i) := by
  rw [diff, sum_powerset_insert h, diff, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun A hA => ?_
  have h' : i ∉ A := fun hi => h (mem_powerset.mp hA hi)
  have e : (univ : Finset ι) \ insert i A = (univ \ A).erase i := by
    ext j
    simp
  rw [card_insert_of_notMem h', e, pow_succ]
  ring

theorem diff_invisible {T : Finset ι} {i : ι} (hi : i ∈ T) {f : Table ι}
    (h : ∀ S, f (S.erase i) = f S) : diff T f = 0 := by
  rw [← insert_erase hi, diff_split _ _ (notMem_erase _ _)]
  simp only [h,diff,sub_self]

theorem diff_peak (T : Finset ι) : diff T peak = 1 := by
  rw [diff, sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset T))]
  · simp [peak]
  · intro A _ hA
    have h : (univ : Finset ι) \ A ≠ univ := by
      intro e
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hA
      exact (mem_sdiff.mp (show i ∈ univ \ A by rw [e]; exact mem_univ i)).2 hi
    simp [peak,h]

omit [Fintype ι] in

theorem bit_erase {A S : Finset ι} {i : ι} (hi : i ∉ A) :
    bit A (S.erase i) = bit A S := by
  have h : A ⊆ S.erase i ↔ A ⊆ S := by
    refine ⟨fun h => h.trans (erase_subset i S), fun h j hj => ?_⟩
    exact mem_erase.mpr ⟨fun e => hi (e ▸ hj), h hj⟩
  simp [bit,h]

theorem diff_bit {A T : Finset ι} (h : #A < #T) : diff T (bit A) = 0 := by
  obtain ⟨i,hi,h'⟩ := not_subset.mp (fun e : T ⊆ A => (not_le.mpr h) (card_le_card e))
  exact diff_invisible hi (fun _ => bit_erase h')

theorem diff_const {T : Finset ι} (h : 0 < #T) (c : ℝ) :
    diff T (fun _ => c) = 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp h
  exact diff_invisible hi (fun _ => rfl)

theorem diff_add (T : Finset ι) (f g : Table ι) (x y : ℝ) :
    diff T (fun S => x * f S + y * g S) = x * diff T f + y * diff T g := by
  simp only [diff, mul_add, sum_add_distrib, mul_sum]
  congr 1 <;> refine sum_congr rfl fun A _ => ?_ <;> ring

omit [Fintype ι] in

theorem bit_mul (A B S : Finset ι) :
    bit A S * bit B S = bit (A ∪ B) S := by
  simp [bit, union_subset_iff]
  split_ifs <;> simp_all

structure PairTable (ι : Type) [Fintype ι] [DecidableEq ι] where
  w : Table ι
  small : ∀ A, w A ≠ 0 → #A = 1 ∨ #A = 2

namespace PairTable

def val (f : PairTable ι) (S : Finset ι) : ℝ :=
  ∑ A, f.w A * bit A S

theorem diff_mul (f : PairTable ι) (A : Finset ι) {T : Finset ι}
    (h : #A + 2 < #T) :
    diff T (fun S => bit A S * f.val S) = 0 := by
  simp only [diff, val, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun B _ => ?_
  by_cases he : f.w B = 0
  · simp [he]
  have h' : #(A ∪ B) < #T := by
    have := f.small B he
    have := card_union_le A B
    omega
  calc
    _ = f.w B * diff T (bit (A ∪ B)) := by
      rw [diff, mul_sum]
      refine sum_congr rfl fun S _ => ?_
      rw [← bit_mul]
      ring
    _ = _ := by rw [diff_bit h',mul_zero]

theorem diff_zero (f : PairTable ι) {T : Finset ι} (h : 2 < #T) : diff T f.val = 0 := by
  simpa [bit] using f.diff_mul ∅ (T := T) (by simpa using h)

theorem val_eq (f : PairTable ι) (S : Finset ι) : f.val S = ∑ A ∈ S.powerset, f.w A := by
  simp only [val,bit,mul_ite,mul_one,mul_zero,← sum_filter]
  congr 1
  ext A
  simp

theorem coeff_eq {f : PairTable ι} {A : Finset ι}
    (h : ∀ B, B ⊂ A → f.w B = 0) : f.val A = f.w A := by
  rw [val_eq,sum_eq_single_of_mem A (mem_powerset.mpr Subset.rfl)]
  exact fun B hB hne => h B (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hB,hne⟩)

theorem w_zero (f : PairTable ι) {A : Finset ι}
    (h : ∀ B, B ⊆ A → f.val B = 0) : f.w A = 0 := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rw [← coeff_eq (f := f) (A := A) (fun B hB => ih B hB
      (fun C hC => h C (hC.trans hB.1)))]
    exact h _ Subset.rfl

theorem singleton (f : PairTable ι) (i : ι) : f.val {i} = f.w {i} := by
  refine coeff_eq fun B hB => ?_
  by_contra hn
  have := f.small B hn
  have := card_lt_card hB
  rw [card_singleton] at this
  omega

theorem invisible {f : PairTable ι} {i : ι}
    (hw : ∀ B, i ∈ B → f.w B = 0) (S : Finset ι) :
    f.val (S.erase i) = f.val S := by
  refine sum_congr rfl fun A _ => ?_
  by_cases hi : i ∈ A
  · rw [hw A hi,zero_mul,zero_mul]
  · rw [bit_erase hi]

theorem empty_val (f : PairTable ι) : f.val ∅ = 0 := by
  rw [val_eq]
  refine sum_eq_zero fun A hA => ?_
  by_contra hn
  have := f.small A hn
  have := card_le_card (mem_powerset.mp hA)
  rw [card_empty] at this
  omega

end PairTable

def shift (f : Table ι) (A : Finset ι) (t : ℝ) : Table ι := fun S => t * f A + f S

theorem diff_shift (f : PairTable ι) (A : Finset ι) (t : ℝ)
    {T : Finset ι} (h : 2 < #T) : diff T (shift f.val A t) = 0 := by
  rw [show shift f.val A t = (fun S => 1 * (t * f.val A) + 1 * f.val S)
    by ext; simp [shift],diff_add T (fun _ => t * f.val A) f.val, f.diff_zero h,
    diff_const (by omega : 0 < #T)]
  ring

open Filter

theorem clip_line (x y : ℝ) (hx : 0 < x) :
    ∀ᶠ t : ℝ in atTop, 0 ≤ t * x + y := by
  filter_upwards [eventually_ge_atTop (-y/x)] with t ht
  linarith [(div_le_iff₀ hx).mp ht]

theorem diff_active (f : PairTable ι) {T : Finset ι} (h : 2 < #T)
    (A : Finset ι) :
    ∀ᶠ t : ℝ in atTop, diff T (liftPos (shift f.val A t)) =
      if f.val A = 0 then diff T (liftPos f.val) else 0 := by
  rcases lt_trichotomy (f.val A) 0 with hn|hz|hp
  · rw [ite_eq_right hn.ne]
    have hneg : ∀ᶠ t : ℝ in atTop, ∀ S : Finset ι, 0 ≤ t * (-f.val A) + -f.val S :=
      eventually_all.mpr fun S => clip_line _ _ (neg_pos.mpr hn)
    filter_upwards [hneg] with t ht
    rw [show liftPos (shift f.val A t) = (fun _ => (0:ℝ)) from by
      ext S
      exact max_eq_left (by unfold shift; linarith [ht S]), diff_const (by omega)]
  · filter_upwards with t
    rw [show shift f.val A t = f.val from by ext; simp [shift,hz], ite_eq_left hz]
  · rw [ite_eq_right hp.ne']
    have hpos : ∀ᶠ t : ℝ in atTop, ∀ S : Finset ι, 0 ≤ t * f.val A + f.val S :=
      eventually_all.mpr fun S => clip_line _ _ hp
    filter_upwards [hpos] with t ht
    rw [show liftPos (shift f.val A t) = shift f.val A t from funext fun S =>
      max_eq_right (ht S), diff_shift f A t h]

def Fits (r f g : PairTable ι) (u v : ℝ) : Prop :=
  ∀ A S : Finset ι, A ⊆ S ∨ S ⊆ A → ∀ t : ℝ, 0 ≤ t →
    shift peak A t S = shift r.val A t S +
      (u * liftPos (shift f.val A t) S + v * liftPos (shift g.val A t) S)

theorem Fits.swap {r f g : PairTable ι} {u v : ℝ} (h : Fits r f g u v) :
    Fits r g f v u := by
  intro A S hAS t ht
  rw [h A S hAS t ht, add_comm (u * _)]

theorem Fits.cube {r f g : PairTable ι} {u v : ℝ}
    (h : Fits r f g u v) (S : Finset ι) :
    peak S = r.val S + (u * liftPos f.val S + v * liftPos g.val S) := by
  simpa [liftPos,shift] using h S S (.inl Subset.rfl) 0 le_rfl

end

end PairFaces

namespace PairFaces

open Finset Filter

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {r f g : PairTable ι} {u v : ℝ} {A B T : Finset ι}

namespace Fits

theorem test (h : Fits r f g u v) (hT : 2 < #T)
    (ad : A ⊆ univ \ T ∨ A = univ) :
    u * (if f.val A = 0 then diff T (liftPos f.val) else 0) +
    v * (if g.val A = 0 then diff T (liftPos g.val) else 0) = 1 := by
  obtain ⟨t,ht,hf,hg⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((diff_active f hT A).and (diff_active g hT A))).exists
  rw [← hf, ← hg, ← diff_add]
  let H : Table ι := fun S => u * liftPos (shift f.val A t) S +
    v * liftPos (shift g.val A t) S
  have e : diff T (shift peak A t) =
      diff T (fun S => 1 * shift r.val A t S + 1 * H S) := by
    refine sum_congr rfl fun D hD => ?_
    have hsub : A ⊆ univ \ D ∨ univ \ D ⊆ A := by
      rcases ad with a | a
      · exact Or.inl (a.trans (sdiff_subset_sdiff Subset.rfl (mem_powerset.mp hD)))
      · rw [a]
        exact Or.inr (subset_univ _)
    simp only [one_mul,H,h A _ hsub t ht]
  rw [diff_add T (shift r.val A t) H, diff_shift r A t hT, one_mul, one_mul, zero_add] at e
  change diff T H = 1
  rw [← e, show shift peak A t = (fun S => 1 * (t * peak A) + 1 * peak S)
    by ext; simp [shift], diff_add T (fun _ => t * peak A) peak,
    diff_peak,diff_const (by omega : 0 < #T)]
  ring

theorem base (h : Fits r f g u v) (hT : 2 < #T) :
    u * diff T (liftPos f.val) + v * diff T (liftPos g.val) = 1 := by
  simpa only [PairTable.empty_val, ite_true] using
    h.test hT (A := ∅) (Or.inl (empty_subset _))

theorem anchor (h : Fits r f g u v) (hT : 2 < #T)
    (ad : A ⊆ univ \ T ∨ A = univ) (ha : f.val A ≠ 0) :
    u * diff T (liftPos f.val) = 0 ∧ v * diff T (liftPos g.val) = 1 := by
  have e := h.test hT ad
  rw [ite_eq_right ha,mul_zero,zero_add] at e
  split_ifs at e
  · exact ⟨by linarith [h.base hT],e⟩
  · simp at e

theorem disjoint_value (h : Fits r f g u v) (ha : f.val A ≠ 0)
    (hb : g.val B ≠ 0) (hc : #(A ∪ B) + 3 ≤ Fintype.card ι) : False := by
  let T := (univ : Finset ι) \ (A ∪ B)
  have hT : 2 < #T := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  have eq : univ \ T = A ∪ B := by
    ext i
    simp [T]
  have e := h.anchor hT (Or.inl (show A ⊆ univ \ T by rw [eq];exact subset_union_left)) ha
  have e' := h.swap.anchor hT
    (Or.inl (show B ⊆ univ \ T by rw [eq];exact subset_union_right)) hb
  linarith

theorem null_table (hz : ∀ A : Finset ι, #A ≤ 2 → f.val A = 0) :
    liftPos f.val = fun _ => 0 := by
  ext S
  have e : f.val S = 0 := by
    refine sum_eq_zero fun A _ => ?_
    by_cases hf : f.w A = 0
    · rw [hf,zero_mul]
    · apply False.elim
      apply hf
      exact f.w_zero fun B hB => hz B (by
        have := card_le_card hB
        have := f.small A hf
        omega)
  simp [liftPos,e]

theorem active (h : Fits r f g u v) (hn : 5 ≤ Fintype.card ι) :
    u ≠ 0 ∧ ∃ S : Finset ι, #S ≤ 2 ∧ f.val S ≠ 0 := by
  have hx : ∃ T : Finset ι, 2 < #T ∧ u * diff T (liftPos f.val) ≠ 0 := by
    by_contra! hall
    have gz : ∀ S : Finset ι, #S ≤ 2 → g.val S = 0 := by
      intro S hs
      by_contra hne
      have hT : 2 < #(univ \ S) := by
        rw [card_sdiff_of_subset (subset_univ _),card_univ]
        omega
      have sub : S ⊆ univ \ (univ \ S) := by intro x he; simp [he]
      have := (h.swap.anchor hT (Or.inl sub) hne).2
      linarith [hall _ hT]
    have zero := null_table gz
    have hT : 2 < #(univ : Finset ι) := by rw [card_univ];omega
    have eq := h.base hT
    rw [hall _ hT,zero,diff_const (by omega)] at eq
    simp at eq
  obtain ⟨T,hT,he⟩ := hx
  refine ⟨left_ne_zero_of_mul he, ?_⟩
  by_contra! hz
  have zero := null_table hz
  rw [zero,diff_const (by omega),mul_zero] at he
  contradiction

theorem top_zero (h : Fits r f g u v) (hn : 5 ≤ Fintype.card ι) : f.val univ = 0 := by
  by_contra hf
  obtain ⟨S,hs,hg⟩ := (h.swap.active hn).2
  have hT : 2 < #(univ \ S) := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  have sub : S ⊆ univ \ (univ \ S) := by intro x he; simp [he]
  have e := (h.swap.anchor hT (Or.inl sub) hg).2
  have e' := (h.anchor hT (Or.inr rfl) hf).1
  linarith

theorem singleton_zero (h : Fits r f g u v) (hn : 5 ≤ Fintype.card ι)
    (i : ι) : f.val {i} = 0 := by
  by_contra hfi
  have invisible : ∀ S, g.val (S.erase i) = g.val S := by
    refine PairTable.invisible fun B hi => ?_
    by_contra hb
    apply hb
    refine g.w_zero fun A hA => ?_
    by_contra hg
    · have hc := g.small B hb
      exact h.disjoint_value hfi hg (by
        have := card_le_card (union_subset_iff.mpr ⟨singleton_subset_iff.mpr hi,hA⟩)
        omega)
  have hf0 : ∀ S, i ∉ S → f.val S = 0 := by
    intro S ht
    rw [PairTable.val_eq]
    refine sum_eq_zero fun B hB => ?_
    by_contra hb
    have hc := f.small B hb
    refine hb (f.w_zero fun A hA => ?_)
    by_contra ha
    have hT : 2 < #(univ \ A) := by
      have := card_le_card hA
      rw [card_sdiff_of_subset (subset_univ _),card_univ]
      omega
    have sub : A ⊆ univ \ (univ \ A) := by intro x he; simp [he]
    have hit : i ∈ univ \ A :=
      mem_sdiff.mpr ⟨mem_univ _,fun hi => ht (mem_powerset.mp hB (hA hi))⟩
    have eq := (h.anchor hT (Or.inl sub) ha).2
    rw [diff_invisible hit (by intro C; simp only [liftPos,invisible]),mul_zero] at eq
    exact zero_ne_one eq
  have hI : 2 < #(univ : Finset ι) := by rw [card_univ]; omega
  let T := (univ : Finset ι).erase i
  have hT : 2 < #T := by
    simp only [T,card_erase_of_mem (mem_univ _),card_univ]
    omega
  have sub : ({i} : Finset ι) ⊆ univ \ T := by simp [T]
  have e := (h.anchor hT (Or.inl sub) hfi).1
  have e' := h.base hI
  have eq : diff univ (liftPos f.val) = diff T (liftPos f.val) := by
    have p := diff_split T (liftPos f.val) (show i ∉ T from notMem_erase _ _)
    rw [show insert i T = univ from insert_erase (mem_univ i)] at p
    simpa [liftPos,hf0 _ (notMem_erase i _)] using p
  rw [eq,e,diff_invisible (mem_univ i) (by intro C; simp only [liftPos,invisible])] at e'
  simp at e'

end Fits

end

end PairFaces

namespace PairFaces

open Finset

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {r f g : PairTable ι} {u v : ℝ} {A B S : Finset ι}

def EdgesOnly (f : PairTable ι) : Prop := ∀ A, f.w A ≠ 0 → #A = 2

theorem EdgesOnly.weight (h : EdgesOnly f) (hc : #A ≤ 2) :
    f.val A = f.w A := by
  refine PairTable.coeff_eq fun B hB => ?_
  by_contra hn
  have := h B hn
  have := card_lt_card hB
  omega

def envelope (f : PairTable ι) (S : Finset ι) : ℝ :=
  ∑ A ∈ S.powerset, max 0 (f.w A)

theorem strict_gap (ha : 0 < f.w A) (hb : f.w B < 0)
    (as' : A ⊆ S) (bs : B ⊆ S) : liftPos f.val S < envelope f S := by
  rw [liftPos,PairTable.val_eq,envelope,max_lt_iff]
  constructor
  · exact sum_pos' (fun i _ => le_max_left _ _)
      ⟨A,mem_powerset.mpr as',lt_max_of_lt_right ha⟩
  · exact sum_lt_sum (fun i _ => le_max_right _ _)
      ⟨B,mem_powerset.mpr bs,lt_max_of_lt_left hb⟩

theorem no_gap (h : ∀ C ∈ S.powerset, g.w C ≠ 0 →
    ∀ D ∈ S.powerset, g.w D ≠ 0 → C = D) : liftPos g.val S = envelope g S := by
  rw [liftPos,PairTable.val_eq,envelope]
  by_cases hz : ∃ C ∈ S.powerset, g.w C ≠ 0
  · obtain ⟨C,hC,hc⟩ := hz
    have e : ∀ D ∈ S.powerset, D ≠ C → g.w D = 0 := by
      intro D hD hd
      exact by_contra fun hne => hd (h D hD hne C hC hc)
    rw [sum_eq_single_of_mem C hC e, sum_eq_single_of_mem C hC]
    exact fun D hD hd => by simp [e D hD hd]
  · push Not at hz
    rw [sum_eq_zero hz,sum_eq_zero (f := fun i => max 0 (g.w i))]
    · simp
    · intro i hi
      simp [hz i hi]

namespace Fits

theorem edges (h : Fits r f g u v) (hn : 5 ≤ Fintype.card ι) : EdgesOnly f := by
  intro A hA
  refine (f.small A hA).resolve_left fun he => ?_
  obtain ⟨i,rfl⟩ := card_eq_one.mp he
  exact hA ((f.singleton i).symm.trans (h.singleton_zero hn i))

theorem apart (h : Fits r f g u v) (hn : 5 ≤ Fintype.card ι) (ha : f.w A ≠ 0) :
    g.w A = 0 := by
  by_contra hg
  have hA := h.edges hn A ha
  rw [← (h.edges hn).weight hA.le] at ha
  rw [← (h.swap.edges hn).weight hA.le] at hg
  exact h.disjoint_value ha hg (by rw [union_idempotent];omega)

theorem remainder_edges (h : Fits r f g u v) (hn : 5 ≤ Fintype.card ι) :
    EdgesOnly r := by
  intro A hA
  refine (r.small A hA).resolve_left fun he => ?_
  obtain ⟨i,rfl⟩ := card_eq_one.mp he
  have hi : ({i} : Finset ι) ≠ univ := fun e => by
    have := congrArg card e
    rw [card_singleton,card_univ] at this
    omega
  have e := h.cube {i}
  simp only [peak,ite_eq_right hi,liftPos,r.singleton,h.singleton_zero hn i,
    h.swap.singleton_zero hn i,max_self,mul_zero,add_zero] at e
  exact hA e.symm

theorem expand (h : Fits r f g u v) (hn : 5 ≤ Fintype.card ι) (S : Finset ι) :
    0 = r.val S + (u * envelope f S + v * envelope g S) := by
  rw [PairTable.val_eq,envelope,envelope,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  symm
  refine sum_eq_zero fun A _ => ?_
  by_cases ha : #A ≤ 2
  · have hne : A ≠ univ := fun e => by rw [e,card_univ] at ha; omega
    have e := h.cube A
    rw [peak,ite_eq_right hne,liftPos,liftPos,(h.remainder_edges hn).weight ha,
      (h.edges hn).weight ha,(h.swap.edges hn).weight ha] at e
    exact e.symm
  · have er : r.w A = 0 := by_contra fun he => ha ((h.remainder_edges hn A he).le)
    have ef : f.w A = 0 := by_contra fun he => ha ((h.edges hn A he).le)
    have eg : g.w A = 0 := by_contra fun he => ha ((h.swap.edges hn A he).le)
    simp [er,ef,eg]

theorem two_edges (h : Fits r f g u v) (hn : 5 ≤ Fintype.card ι)
    (ha : f.w A ≠ 0) (hb : f.w B ≠ 0) (hab : A ≠ B)
    (hc : #(A ∪ B) ≤ 3) :
    liftPos g.val (A ∪ B) = envelope g (A ∪ B) := by
  have ha' : A ∈ powersetCard 2 (A ∪ B) :=
    mem_powersetCard.mpr ⟨subset_union_left, h.edges hn A ha⟩
  have hb' : B ∈ (powersetCard 2 (A ∪ B)).erase A :=
    mem_erase.mpr ⟨hab.symm,mem_powersetCard.mpr ⟨subset_union_right,h.edges hn B hb⟩⟩
  have small : #(((powersetCard 2 (A ∪ B)).erase A).erase B) ≤ 1 := by
    rw [card_erase_of_mem hb',card_erase_of_mem ha',card_powersetCard]
    have hle := Nat.choose_le_choose 2 hc
    norm_num [Nat.choose] at hle
    omega
  have mem : ∀ C ∈ (A ∪ B).powerset, g.w C ≠ 0 →
      C ∈ ((powersetCard 2 (A ∪ B)).erase A).erase B := by
    intro C hC hg
    refine mem_erase.mpr ⟨fun e => hg (e.symm ▸ h.apart hn hb),mem_erase.mpr
      ⟨fun e => hg (e.symm ▸ h.apart hn ha), mem_powersetCard.mpr
        ⟨mem_powerset.mp hC,h.swap.edges hn C hg⟩⟩⟩
  exact no_gap fun C hC h1 D hD h2 =>
    card_le_one.mp small _ (mem C hC h1) _ (mem D hD h2)

theorem separate (h : Fits r f g u v) (hn : 5 ≤ Fintype.card ι)
    (ha : 0 < f.w A) (hb : f.w B < 0) : Disjoint A B := by
  by_contra hd
  have hc : #(A ∪ B) ≤ 3 := by
    have hi : 0 < #(A ∩ B) := card_pos.mpr
      (nonempty_iff_ne_empty.mpr (fun he => hd (disjoint_iff_inter_eq_empty.mpr he)))
    have he := card_union_add_card_inter A B
    rw [h.edges hn A ha.ne',h.edges hn B hb.ne] at he
    omega
  have hne : A ∪ B ≠ univ := fun he => by rw [he,card_univ] at hc;omega
  have e := h.cube (A ∪ B)
  rw [peak,ite_eq_right hne,h.two_edges hn ha.ne' hb.ne
    (fun he => ha.not_ge (he.symm ▸ hb.le)) hc] at e
  have eq : u * liftPos f.val (A ∪ B) = u * envelope f (A ∪ B) := by
    linarith [h.expand hn (A ∪ B)]
  exact (strict_gap ha hb subset_union_left subset_union_right).ne
    (mul_left_cancel₀ (h.active hn).1 eq)

end Fits

end

end PairFaces

namespace PairFaces

open Finset

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {r f g : PairTable ι} {u v : ℝ} {A B S : Finset ι}

theorem eval_screen (f : PairTable ι) (B : Finset ι)
    (h : ∀ C, C ≠ B → f.w C ≤ 0)
    (ht : f.val univ = 0) (S : Finset ι) :
    liftPos f.val S = bit B S * f.val S := by
  rw [bit,liftPos]
  split_ifs with hb
  · rw [one_mul,max_eq_right]
    rw [← ht]
    unfold PairTable.val
    refine sum_le_sum fun C _ => ?_
    by_cases hc : C ⊆ S
    · simp [bit,hc]
    · have hn : C ≠ B := fun e => hc (e.symm ▸ hb)
      simpa [bit,hc] using h C hn
  · rw [zero_mul,PairTable.val_eq,max_eq_left]
    exact sum_nonpos fun C hc => h C (fun e => hb (e ▸ mem_powerset.mp hc))

def flip (f : PairTable ι) : PairTable ι where
  w A := -f.w A
  small A h := f.small A (by simpa using h)

theorem flip_val (f : PairTable ι) (S : Finset ι) : (flip f).val S = -f.val S := by
  simp [PairTable.val_eq,flip]

theorem screen_degree (he : EdgesOnly f) (hn : 5 ≤ Fintype.card ι)
    (ht : f.val univ = 0)
    (h : ∀ A B, 0 < f.w A → 0 < f.w B → A = B) :
    diff univ (liftPos f.val) = 0 := by
  by_cases hp : ∃ B, 0 < f.w B
  · obtain ⟨B,hB⟩ := hp
    have hf : ∀ C, C ≠ B → f.w C ≤ 0 := fun C hc =>
      le_of_not_gt fun ha => hc (h C B ha hB)
    rw [funext (eval_screen f B hf ht)]
    exact f.diff_mul B (by rw [he B hB.ne',card_univ];omega)
  · push Not at hp
    have e : liftPos f.val = (fun _ => 0) := by
      ext S
      rw [liftPos,PairTable.val_eq,max_eq_left]
      exact sum_nonpos fun C _ => hp C
    rw [e,diff_const (by rw [card_univ]; omega)]

omit [Fintype ι] in

theorem two_union (ha : #A = 2) (hb : #B = 2) (hne : A ≠ B) : 3 ≤ #(A ∪ B) := by
  by_contra! hc
  have e : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by omega)
  have e' : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by omega)
  exact hne (e.trans e'.symm)

namespace Fits

theorem small_degree (h : Fits r f g u v) (hn : 5 ≤ Fintype.card ι)
    (he : Fintype.card ι = 5) :
    diff univ (liftPos f.val) = 0 := by
  by_cases hp : ∀ A B, 0 < f.w A → 0 < f.w B → A = B
  · exact screen_degree (h.edges hn) hn (h.top_zero hn) hp
  push Not at hp
  obtain ⟨A,B,ha,hb,hab⟩ := hp
  have hneg : ∀ C D, 0 < (flip f).w C → 0 < (flip f).w D → C = D := by
    intro C D hc hd
    simp only [flip, neg_pos] at hc hd
    by_contra hcd
    have d : Disjoint (A ∪ B) (C ∪ D) := by
      rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
      exact ⟨⟨h.separate hn ha hc, h.separate hn ha hd⟩,
        h.separate hn hb hc, h.separate hn hb hd⟩
    have hk := card_le_univ ((A ∪ B) ∪ (C ∪ D))
    rw [card_union_of_disjoint d,he] at hk
    have := two_union (h.edges hn A ha.ne') (h.edges hn B hb.ne') hab
    have := two_union (h.edges hn C hc.ne) (h.edges hn D hd.ne) hcd
    omega
  have e : EdgesOnly (flip f) := fun A ha => h.edges hn A (by simpa [flip] using ha)
  have e' := screen_degree e hn (by rw [flip_val,h.top_zero hn,neg_zero]) hneg
  have id : liftPos f.val = fun S => 1 * f.val S + 1 * liftPos (flip f).val S := by
    ext S
    simp only [liftPos,flip_val,one_mul]
    rcases le_total 0 (f.val S) with hs|hs
    · rw [max_eq_right hs,max_eq_left (neg_nonpos.mpr hs),add_zero]
    · rw [max_eq_left hs,max_eq_right (neg_nonneg.mpr hs),add_neg_cancel]
  rw [id,diff_add _ f.val (liftPos (flip f).val),e',f.diff_zero (by rw [card_univ];omega)]
  ring

theorem large_degree (h : Fits r f g u v) (hn : 5 < Fintype.card ι) :
    diff univ (liftPos f.val) = 0 := by
  obtain ⟨B,hB,hg⟩ := (h.swap.active hn.le).2
  have hgb : g.w B ≠ 0 := ((h.swap.edges hn.le).weight hB) ▸ hg
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #B by rw [h.swap.edges hn.le B hgb];omega)
  have hf : ∀ A, i ∈ A → f.w A = 0 := by
    intro A ha
    by_contra hne
    have hA := h.edges hn.le A hne
    have hva : f.val A ≠ 0 := by rwa [(h.edges hn.le).weight hA.le]
    have hi' : 0 < #(A ∩ B) := card_pos.mpr ⟨i,mem_inter.mpr ⟨ha,hi⟩⟩
    have := card_union_add_card_inter A B
    exact h.disjoint_value hva hg (by omega)
  exact diff_invisible (mem_univ i) fun A => by simp only [liftPos,PairTable.invisible hf]

theorem degree (h : Fits r f g u v) (hn : 5 ≤ Fintype.card ι) :
    diff univ (liftPos f.val) = 0 := by
  rcases hn.eq_or_lt with he|ht
  · exact h.small_degree hn he.symm
  · exact h.large_degree ht

end Fits

theorem obstruction (hn : 5 ≤ Fintype.card ι) (h : Fits r f g u v) : False := by
  have hb := h.base (T := univ) (by rw [card_univ];omega)
  rw [h.degree hn,h.swap.degree hn] at hb
  simp at hb

end

end PairFaces

namespace PairFaces

open Finset

noncomputable section

abbrev Weights (ι : Type) := ι → ι → ℝ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def row (r : Weights ι) (x : ι → ℝ) := ∑ i, ∑ j, r i j * max (x i) (x j)

def table (r : Weights ι) : PairTable ι where
  w B := ∑ i, ∑ j, if B = ({i,j} : Finset ι) then r i j else 0
  small B h := by
    by_contra hn
    refine h (sum_eq_zero fun i _ => sum_eq_zero fun j _ => ite_eq_right fun e => hn ?_)
    rw [e]
    by_cases h' : i = j
    · simp [h']
    · exact Or.inr (card_pair h')

theorem table_val (r : Weights ι) (S : Finset ι) :
    (table r).val S = ∑ i, ∑ j, r i j * bit {i,j} S := by
  unfold PairTable.val
  simp only [table, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single_of_mem {i,j} (mem_univ _)]
  · simp
  · exact fun B _ h => by rw [ite_eq_right h, zero_mul]

def signal (A S : Finset ι) (t : ℝ) (i : ι) :=
  -(t * bit {i} A + bit {i} S)

omit [Fintype ι] in

theorem pair_value {A S : Finset ι} {t : ℝ} (h : A ⊆ S ∨ S ⊆ A) (ht : 0 ≤ t)
    (i j : ι) :
    max (signal A S t i) (signal A S t j) = -(t * bit {i,j} A + bit {i,j} S) := by
  simp only [signal, bit, singleton_subset_iff, insert_subset_iff]
  by_cases h1 : i ∈ A <;> by_cases h2 : j ∈ A <;>
    by_cases h3 : i ∈ S <;> by_cases h4 : j ∈ S <;>
    simp [h1,h2,h3,h4] <;> first
    | linarith
    | exact (h.elim (fun a => h3 (a h1)) (fun a => h2 (a h4))).elim
    | exact (h.elim (fun a => h4 (a h2)) (fun a => h1 (a h3))).elim

theorem sample_row (r : Weights ι) {A S : Finset ι} {t : ℝ}
    (h : A ⊆ S ∨ S ⊆ A) (ht : 0 ≤ t) :
    row r (signal A S t) = -shift (table r).val A t S := by
  simp only [row, pair_value h ht, shift, table_val, mul_sum,
    ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

def Bare (x : ι → ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ i, x i = 0 ∨ x i = -a ∨ x i = -b

omit [Fintype ι] in

theorem bare_signal {A S : Finset ι} {t : ℝ} (h : A ⊆ S ∨ S ⊆ A) (ht : 0 ≤ t) :
    Bare (signal A S t) := by
  rcases h with h|h
  · refine ⟨1,t+1,zero_le_one,by linarith,fun i => ?_⟩
    by_cases hi : i ∈ A
    · simp [signal,bit,hi,h hi]
    · by_cases hs : i ∈ S <;> simp [signal,bit,hi,hs]
  · refine ⟨t,t+1,ht,by linarith,fun i => ?_⟩
    by_cases hi : i ∈ S
    · simp [signal,bit,hi,h hi]
    · by_cases ha : i ∈ A <;> simp [signal,bit,hi,ha]

def Maximum (x : ι → ℝ) (y : ℝ) := ∃ i, (∀ j, x j ≤ x i) ∧ y = x i

omit [Fintype ι] [DecidableEq ι] in

theorem Maximum.unique {x : ι → ℝ} {y z : ℝ} (hy : Maximum x y)
    (hz : Maximum x z) : y = z := by
  obtain ⟨i,hi,rfl⟩ := hy
  obtain ⟨j,hj,rfl⟩ := hz
  exact le_antisymm (hj i) (hi j)

theorem outside [Nonempty ι] {A S : Finset ι} (h : A ⊆ S) :
    ∃ i : ι, bit {i} A = peak A ∧ bit {i} S = peak S := by
  by_cases hS : S = univ
  · subst S
    by_cases hA : A = univ
    · obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨i,by simp [bit,peak,hA],by simp [bit,peak]⟩
    obtain ⟨i,_,hi⟩ := not_subset.mp (fun he : univ ⊆ A =>
      hA (Subset.antisymm (subset_univ _) he))
    exact ⟨i,by simp [bit,peak,hA,hi],by simp [bit,peak]⟩
  obtain ⟨i,_,hi⟩ := not_subset.mp (fun he : univ ⊆ S =>
    hS (Subset.antisymm (subset_univ _) he))
  have hi' : i ∉ A := fun hx => hi (h hx)
  have hA : A ≠ univ := fun e => hi' (e.symm ▸ mem_univ i)
  exact ⟨i,by simp [bit,peak,hA,hi'],by simp [bit,peak,hS,hi]⟩

theorem peak_le (S : Finset ι) (i : ι) : peak S ≤ bit {i} S := by
  by_cases h : S = univ
  · simp [peak,bit,h]
  · simp [peak,bit,h]; split <;> simp

theorem signal_peak [Nonempty ι] {A S : Finset ι} {t : ℝ}
    (h : A ⊆ S ∨ S ⊆ A) (ht : 0 ≤ t) :
    Maximum (signal A S t) (-shift peak A t S) := by
  obtain ⟨i,hi,hi'⟩ : ∃ i : ι, bit {i} A = peak A ∧ bit {i} S = peak S := by
    rcases h with h|h
    · exact outside h
    · obtain ⟨i,h1,h2⟩ := outside h
      exact ⟨i,h2,h1⟩
  refine ⟨i,fun j => ?_, by simp [signal,shift,hi,hi']⟩
  simp only [signal,hi,hi',neg_le_neg_iff]
  exact add_le_add (mul_le_mul_of_nonneg_left (peak_le A j) ht) (peak_le S j)

omit [DecidableEq ι] in

theorem row_neg (r : Weights ι) (x : ι → ℝ) : row (-r) x = -row r x := by
  simp [row]

omit [DecidableEq ι] in

theorem two_faces (hn : 5 ≤ Fintype.card ι) (r f g : Weights ι) (u v : ℝ)
    (h : ∀ x : ι → ℝ, Bare x → Maximum x (row r x +
      (u * max 0 (row f x) + v * max 0 (row g x)))) : False := by
  classical
  let _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  refine obstruction (r := table r) (f := table (-f)) (g := table (-g)) (u := -u) (v := -v)
    hn ?_
  intro A S has t ht
  have e := (h _ (bare_signal has ht)).unique (signal_peak has ht)
  have ef := sample_row (-f) has ht
  have eg := sample_row (-g) has ht
  rw [row_neg,neg_inj] at ef eg
  rw [ef,eg,sample_row r has ht] at e
  unfold liftPos
  linarith only [e]

end

end PairFaces

namespace PairFaces

open Finset Filter

noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def slope (r : Weights ι) := ∑ i, ∑ j, r i j

theorem row_offset (r : Weights ι) (x : ι → ℝ) (t : ℝ) :
    row r (fun i => x i + t) = t * slope r + row r x := by
  simp only [slope,row,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [max_add_add_right]
  ring

theorem row_constant (r : Weights ι) (t : ℝ) :
    row r (fun _ => t) = t * slope r := by
  simp [slope,row,mul_sum,mul_comm]

theorem scalar_offset (x y : ℝ) :
    ∀ᶠ t : ℝ in atTop, max 0 (t*x+y) = t * max 0 x +
      ((if 0 < x then y else 0) + if x = 0 then max 0 y else 0) := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · filter_upwards [clip_line _ (-y) (neg_pos.mpr hx)] with t ht
    rw [max_eq_left (by linarith : t*x+y ≤ 0),max_eq_left hx.le,
      ite_eq_right hx.not_gt,ite_eq_right hx.ne]
    ring
  · simp [hx]
  · filter_upwards [clip_line _ y hx] with t ht
    rw [max_eq_right ht,max_eq_right hx.le,ite_eq_left hx,ite_eq_right hx.ne']
    ring

variable {r : Weights ι} {U : κ → Weights ι} {v : κ → ℝ}

end

end PairFaces

namespace PairFaces

open Finset Filter

noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem row_linear (r s : Weights ι) (a : ℝ) (x : ι → ℝ) :
    row (fun i j => r i j + a * s i j) x = row r x + a * row s x := by
  simp only [row,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

def linearOn (r : Weights ι) (U : κ → Weights ι) (v a : κ → ℝ) : Weights ι :=
  fun i j => r i j + ∑ k with 0 < a k, v k * U k i j

theorem linearOn_eval (r : Weights ι) (U : κ → Weights ι) (v a : κ → ℝ) (x : ι → ℝ) :
    row (linearOn r U v a) x = row r x + ∑ k with 0 < a k, v k * row (U k) x := by
  simp only [row,linearOn,add_mul,sum_mul,mul_sum,sum_add_distrib]
  congr 1
  rw [sum_comm (s := univ.filter _) (t := univ)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  ring

theorem sum_at_end (U : κ → Weights ι) (v a : κ → ℝ) (x : ι → ℝ) :
    ∀ᶠ t : ℝ in atTop,
    (∑ k, v k * max 0 (t * a k + row (U k) x)) =
      t * (∑ k, v k * max 0 (a k)) +
      ((∑ k with 0 < a k, v k * row (U k) x) +
        ∑ k with a k = 0, v k * max 0 (row (U k) x)) := by
  filter_upwards [eventually_all.mpr (fun k => scalar_offset (a k) (row (U k) x))]
    with t ht
  rw [sum_filter,sum_filter,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [ht k,mul_add,mul_add,mul_ite,mul_ite,mul_zero]
  ring

variable {r : Weights ι} {U : κ → Weights ι} {v a b : κ → ℝ} {c : ℝ}

omit [Fintype κ] in

theorem three_rows (hn : 5 ≤ Fintype.card ι) {S : Finset κ}
    (h' : ∀ x : ι → ℝ, Bare x →
      Maximum x (row r x + ∑ k ∈ S, v k * max 0 (row (U k) x))) :
    3 ≤ #S := by
  classical
  by_contra! hlt
  rcases (show #S = 0 ∨ #S = 1 ∨ #S = 2 by omega) with hz|ho|ht
  · rw [card_eq_zero.mp hz] at h'
    exact two_faces hn r 0 0 0 0 (by simpa using h')
  · obtain ⟨a,ha⟩ := card_eq_one.mp ho
    rw [ha] at h'
    exact two_faces hn r (U a) 0 (v a) 0 (by simpa using h')
  · obtain ⟨a,b,hab,e⟩ := card_eq_two.mp ht
    rw [e] at h'
    exact two_faces hn r (U a) (U b) (v a) (v b) (by simpa [hab] using h')

def Side (r : Weights ι) (U : κ → Weights ι) (v a : κ → ℝ) (c : ℝ) : Prop :=
  ∀ x : ι → ℝ, Bare x → ∀ t : ℝ, 0 ≤ t →
    Maximum x (row r x + (∑ k, v k * max 0 (t * a k + row (U k) x)) - t * c)

def still (a : κ → ℝ) := Finset.univ.filter (fun k => a k = 0)

theorem Side.slope_sum (h : Side r U v a c) :
    (∑ k, v k * max 0 (a k)) = c := by
  obtain ⟨i,_,he⟩ := h (fun _ => 0) ⟨0,0,le_rfl,le_rfl,fun _ => Or.inl rfl⟩ 1 zero_le_one
  simpa [row_constant,sub_eq_zero] using he

theorem Side.intercept (h : Side r U v a c) (x : ι → ℝ) (hx : Bare x) :
    Maximum x (row (linearOn r U v a) x +
      ∑ k ∈ still a, v k * max 0 (row (U k) x)) := by
  obtain ⟨t,ht,he⟩ := ((eventually_ge_atTop (0:ℝ)).and (sum_at_end U v a x)).exists
  obtain ⟨i,hi,hv⟩ := h x hx t ht
  rw [he,h.slope_sum] at hv
  refine ⟨i,hi,?_⟩
  rw [linearOn_eval,still]
  linarith only [hv]

theorem Side.three (hn : 5 ≤ Fintype.card ι) (h : Side r U v a c) :
    3 ≤ #(still a) := three_rows hn h.intercept

theorem still_mem (a : κ → ℝ) (i : κ) : i ∈ still a ↔ a i = 0 := by
  simp [still]

theorem Side.unique_slope (hn : 5 ≤ Fintype.card ι) (h : Side r U v a c)
    (hlt : Fintype.card κ < 5) {i : κ} (hi : a i ≠ 0) :
    v i * max 0 (a i) = c := by
  classical
  rw [← h.slope_sum, sum_eq_single_of_mem i (mem_univ i)]
  intro k _ hki
  have hi' : i ∉ still a := fun p => hi ((still_mem a i).mp p)
  have hk : k ∈ still a := by
    by_contra hh
    have he : k ∉ insert i (still a) := by simp [hki,hh]
    have hc := card_le_univ (insert k (insert i (still a)))
    rw [card_insert_of_notMem he,card_insert_of_notMem hi'] at hc
    have := h.three hn
    omega
  simp [(still_mem a k).mp hk]

theorem Side.join [DecidableEq κ] (h : Side r U v a c) (h' : Side r U v b (-c))
    (d : ∀ k, a k = 0 ∨ b k = 0) (x : ι → ℝ) (hx : Bare x) :
    Maximum x (row (linearOn (linearOn r U v a) U v b) x +
      ∑ k ∈ still a ∩ still b, v k * max 0 (row (U k) x)) := by
  let z := fun k => v k * max 0 (row (U k) x)
  have hu : still a ∪ still b = univ := by
    ext k
    simp only [mem_union,still_mem,mem_univ,iff_true]
    exact d k
  have hs : ∑ j ∈ still a ∪ still b, z j + ∑ j ∈ still a ∩ still b, z j =
      ∑ j ∈ still a, z j + ∑ j ∈ still b, z j := sum_union_inter
  rw [hu] at hs
  obtain ⟨i,hi,he⟩ := h x hx 0 le_rfl
  simp only [zero_mul, zero_add, sub_zero] at he
  have ea := (h.intercept x hx).unique (show Maximum x (x i) from ⟨i,hi,rfl⟩)
  have eb := (h'.intercept x hx).unique (show Maximum x (x i) from ⟨i,hi,rfl⟩)
  refine ⟨i,hi,?_⟩
  rw [linearOn_eval,linearOn_eval]
  rw [linearOn_eval] at ea eb
  unfold z at hs
  linarith only [he,ea,eb,hs]

theorem Side.five (hn : 5 ≤ Fintype.card ι) (hc : c ≠ 0)
    (h : Side r U v a c) (h' : Side r U v b (-c)) :
    5 ≤ Fintype.card κ := by
  classical
  by_contra! hlt
  have d : ∀ k, a k = 0 ∨ b k = 0 := by
    intro k
    by_contra! hd
    have he := h.unique_slope hn hlt hd.1
    have he' := h'.unique_slope hn hlt hd.2
    have hp : 0 ≤ (v k * max 0 (a k)) * (v k * max 0 (b k)) := by
      rw [mul_mul_mul_comm]
      exact mul_nonneg (mul_self_nonneg _) (mul_nonneg (le_max_left _ _) (le_max_left _ _))
    rw [he,he',mul_neg,← sq] at hp
    linarith [sq_pos_of_ne_zero hc]
  have nz : ∀ (t : κ → ℝ), (∑ k, v k * max 0 (t k)) ≠ 0 → ∃ k, t k ≠ 0 := by
    intro t ht
    by_contra! hz
    simp [hz] at ht
  obtain ⟨i,hi⟩ := nz a (by rwa [h.slope_sum])
  obtain ⟨j,hj⟩ := nz b (by rwa [h'.slope_sum,neg_ne_zero])
  have hij : i ≠ j := by intro e; subst j; exact hj ((d i).resolve_left hi)
  let K := still a ∩ still b
  have hK : 3 ≤ #K := three_rows hn (h.join h' d)
  have hj' : j ∉ K := fun hmem => hj ((still_mem b j).mp (mem_inter.mp hmem).2)
  have hi' : i ∉ insert j K := by
    simp only [mem_insert,hij,false_or]
    exact fun hmem => hi ((still_mem a i).mp (mem_inter.mp hmem).1)
  have hu := card_le_univ (insert i (insert j K))
  rw [card_insert_of_notMem hi',card_insert_of_notMem hj'] at hu
  omega

end

end PairFaces

namespace PairFaces

open Finset

noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def Shared (r p : Weights ι) (U : κ → Weights ι) (v w : κ → ℝ) : Prop :=
  ∀ x : ι → ℝ, (∃ a b c : ℝ, ∀ i, x i = a ∨ x i = b ∨ x i = c) →
    Maximum x (row r x + ∑ k, v k * max 0 (row (U k) x + w k * max 0 (row p x)))

def centre (r p : Weights ι) : Weights ι :=
  fun i j => r i j + (1 - slope r) * p i j

def fixedPart (U : κ → Weights ι) (p : Weights ι) : κ → Weights ι :=
  fun k i j => U k i j + (-slope (U k)) * p i j

variable {r p : Weights ι} {U : κ → Weights ι} {v w : κ → ℝ}

theorem Shared.offset (h : Shared r p U v w) (hp : slope p = 1)
    (x : ι → ℝ) (hx : Bare x) (s : ℝ) :
    Maximum x (row (centre r p) x +
      (∑ k, v k * max 0 ((s * slope (U k) + w k * max 0 s) +
        row (fixedPart U p k) x)) - s * (1 - slope r)) := by
  obtain ⟨a,b,_,_,he⟩ := hx
  let y := s - row p x
  obtain ⟨i,hi,hs⟩ := h (fun j => x j + y) ⟨0+y,-a+y,-b+y,fun j =>
    (he j).imp (fun e => congrArg (·+y) e)
      (Or.imp (fun e => congrArg (·+y) e) (fun e => congrArg (·+y) e))⟩
  have hp' : row p (fun j => x j + y) = s := by
    rw [row_offset,hp]
    unfold y
    ring
  have eq : ∀ k, row (U k) (fun j => x j + y) + w k * max 0 (row p (fun j => x j + y)) =
      (s * slope (U k) + w k * max 0 s) + row (fixedPart U p k) x := by
    intro k
    unfold fixedPart
    rw [hp',row_offset,row_linear]
    unfold y
    ring
  simp only [eq] at hs
  rw [row_offset] at hs
  refine ⟨i,fun j => le_of_add_le_add_right (hi j),?_⟩
  unfold centre
  rw [row_linear]
  unfold y at hs
  linarith only [hs]

theorem Shared.up (h : Shared r p U v w) (hp : slope p = 1) :
    Side (centre r p) (fixedPart U p) v (fun k => slope (U k) + w k) (1 - slope r) := by
  intro x hx t ht
  simpa only [max_eq_right ht,mul_add,add_mul,mul_comm t] using h.offset hp x hx t

theorem Shared.down (h : Shared r p U v w) (hp : slope p = 1) :
    Side (centre r p) (fixedPart U p) v (fun k => -slope (U k)) (-(1 - slope r)) := by
  intro x hx t ht
  simpa only [max_eq_left (neg_nonpos.mpr ht),mul_zero,add_zero,mul_neg,neg_mul] using
    h.offset hp x hx (-t)

end

end PairFaces

theorem PairFaces.shared_bound :
  (by
  classical
  exact
    ∀ (n q : ℕ), 5 ≤ n →
    ∀ (R H : Fin n → Fin n → ℝ) (U : Fin q → Fin n → Fin n → ℝ) (v w : Fin q → ℝ),
      let P := fun (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) =>
        ∑ i, ∑ j, W i j * max (x i) (x j)
      let D := fun W : Fin n → Fin n → ℝ => ∑ i, ∑ j, W i j
      D H = 1 →
      (∀ x : Fin n → ℝ, (∃ a b c : ℝ, ∀ i, x i = a ∨ x i = b ∨ x i = c) →
        ∃ i, (∀ j, x j ≤ x i) ∧
          P R x + (∑ k, v k * max 0 (P (U k) x + w k * max 0 (P H x))) = x i) →
      3 ≤ (Finset.univ.filter (fun k => D (U k) = 0)).card ∧
      3 ≤ (Finset.univ.filter (fun k => D (U k) + w k = 0)).card ∧
      (D R ≠ 1 → 5 ≤ q)) := by
  intro n q hn R H U v w
  dsimp only
  intro hp h
  have hn' : 5 ≤ Fintype.card (Fin n) := by simpa using hn
  have test : PairFaces.Shared R H U v w := h
  have upper := test.up hp
  have lower := test.down hp
  refine ⟨?_,upper.three hn',?_⟩
  · simpa [PairFaces.still,PairFaces.slope] using lower.three hn'
  · intro hr
    have hc : 1 - PairFaces.slope R ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
    simpa using upper.five hn' hc lower

theorem Conjectures.ReluMaxWidth.PairFaces : (by
  classical
  exact
    ∀ (n q : ℕ), 5 ≤ n →
    ∀ (R H : Fin n → Fin n → ℝ) (U : Fin q → Fin n → Fin n → ℝ) (v w : Fin q → ℝ),
      let P := fun (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) =>
        ∑ i, ∑ j, W i j * max (x i) (x j)
      let D := fun W : Fin n → Fin n → ℝ => ∑ i, ∑ j, W i j
      D H = 1 →
      (∀ x : Fin n → ℝ, (∃ a b c : ℝ, ∀ i, x i = a ∨ x i = b ∨ x i = c) →
        ∃ i, (∀ j, x j ≤ x i) ∧
          P R x + (∑ k, v k * max 0 (P (U k) x + w k * max 0 (P H x))) = x i) →
      3 ≤ (Finset.univ.filter (fun k => D (U k) = 0)).card ∧
      3 ≤ (Finset.univ.filter (fun k => D (U k) + w k = 0)).card ∧
      (D R ≠ 1 → 5 ≤ q)) := by
  exact PairFaces.shared_bound
