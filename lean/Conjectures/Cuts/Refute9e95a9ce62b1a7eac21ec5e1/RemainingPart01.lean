import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Walk
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Leaf
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Finish
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.RowControl
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.LocalReadings

/- WalkSound -/
section

/- Follow the greatest remaining option at every node. The arithmetic
   budget tracks the number of missing arms, while the union invariant
   preserves exactly the alternatives of the chosen plan. -/
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04.Scan
open FourPlan Wide

variable {f : ℕ → ℕ} {L R : Block} {H : Family} {S : Finset Alt}
  {M : ℕ → ℕ → ℕ} {k n m B r z : ℕ} {A : List ℕ}
  {deny : ℕ → ℕ} {finish : List ℕ → Bool}

structure Branch (L : Block) (S : Finset Alt) (A : List ℕ) (R : Block)
    (B r : ℕ) : Prop where
  used : ∀ j ∈ A, key S (par ∩ L) j
  todo : ∀ j ∈ R, key S (par ∩ L) j
  inj : Set.InjOn (choice (par ∩ L)) (↑R : Set ℕ)
  on : ∀ j ∈ R, B.testBit j = true
  count : (∑ j ∈ R, (atoms j).length) = r
  total : (A.flatMap atoms).length + r = 6
  cover : (A.map (choice (par ∩ L))).toFinset ∪ R.image (choice (par ∩ L)) = S

lemma initialBranch (s : Plan L H S) (initial : ∀ n, key S (par ∩ L) n → B.testBit n = true) :
    ∃ R, Branch L S [] R B 6 := by
  obtain ⟨R,h,eq,inj,count⟩ := planNumbers s
  have v : ∀ j ∈ R, key S (par ∩ L) j := by
    intro j hj
    exact ⟨h j hj,eq ▸ mem_image_of_mem (choice (par ∩ L)) hj⟩
  exact ⟨R,by simp,v,inj,fun j hj => initial j (v j hj),count,rfl,by simp [eq]⟩

def afterPick (k n B : ℕ) (deny : ℕ → ℕ) :=
  Nat.land (Nat.land B (further (flexible (column k)) n))
    (if Nat.ble 336 n then deny n else allCodes)

lemma Branch.advance (a : Branch L S A R B r) (ctx : Setting f L H S M k)
    (safe : ∀ n m, key S (par ∩ L) n → key S (par ∩ L) m → 336 ≤ n → m < n →
      (deny n).testBit m = true)
    (top : n ∈ R) (mx : ∀ j ∈ R, j ≤ n) :
    Branch L S (n :: A) (R.erase n) (afterPick k n B deny) (r - units n) := by
  have v := a.todo n top
  have eq := units_eq n (mem_range.mpr v.1)
  have sums := add_sum_erase R (fun j => (atoms j).length) top
  rw [a.count] at sums
  refine ⟨?_,fun j hj => a.todo j (mem_erase.mp hj).2,
    fun _ hi _ hj e => a.inj (mem_erase.mp hi).2 (mem_erase.mp hj).2 e,?_,?_,?_,?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with rfl|h
    · exact v
    · exact a.used j h
  · intro m hm
    obtain ⟨ne,rm⟩ := mem_erase.mp hm
    have lt := lt_of_le_of_ne (mx m rm) ne
    have w := a.todo m rm
    have x := step_on ctx v w (fun e => ne (a.inj rm top e.symm)) lt
    change ((B &&& further (flexible (column k)) n) &&&
      (if Nat.ble 336 n then deny n else allCodes)).testBit m = true
    rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true]
    refine ⟨⟨a.on m rm,x⟩,?_⟩
    split
    next h => exact safe n m v w (Nat.le_of_ble_eq_true h) lt
    · rw [allCodes,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true w.1
  · omega
  · rw [List.flatMap_cons,List.length_append]
    have := a.total
    omega
  · have e : insert (choice (par ∩ L) n) ((R.erase n).image (choice (par ∩ L))) =
        R.image (choice (par ∩ L)) := by rw [← image_insert,insert_erase top]
    rw [List.map_cons,List.toFinset_cons,← a.cover,← e]
    ext q
    simp only [mem_union,mem_insert]
    tauto

lemma Branch.close (a : Branch L S A R B r) (s : Plan L H S)
    (finish_false : ∀ A : List ℕ, (∀ j ∈ A, j < 392 ∧ Valid L H (choice (par ∩ L) j)) →
      (A.map (choice (par ∩ L))).toFinset.biUnion Alt.arms = broken L →
      (A.flatMap atoms).length = 6 → finish A = true → False)
    (e : r = 0) (h : finish A = true) : False := by
  have empty : R = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    have z : (atoms j).length ≤ r := by
      rw [← a.count]
      exact single_le_sum (f := fun i => (atoms i).length) (fun _ _ => Nat.zero_le _) hj
    have pos : 0 < (atoms j).length := by
      unfold atoms
      dsimp only
      split <;> simp
    omega
  have c := a.cover
  rw [empty,image_empty,union_empty] at c
  apply finish_false A (fun j hj => ⟨(a.used j hj).1,(a.used j hj).valid s⟩)
  · rw [c,s.cover]
  · simpa [e] using a.total
  · exact h

lemma walk_branch (ctx : Setting f L H S M k)
    (safe : ∀ n m, key S (par ∩ L) n → key S (par ∩ L) m → 336 ≤ n → m < n →
      (deny n).testBit m = true)
    (finish_false : ∀ A : List ℕ, (∀ j ∈ A, j < 392 ∧ Valid L H (choice (par ∩ L) j)) →
      (A.map (choice (par ∩ L))).toFinset.biUnion Alt.arms = broken L →
      (A.flatMap atoms).length = 6 → finish A = true → False)
    (a : Branch L S A R B r)
    (walk : walkQ finish (flexible (column k)) (column k) deny z r B A = true) : False := by
  induction z generalizing A R B r with
  | zero =>
    rw [walkQ,Bool.and_eq_true,beq_iff_eq] at walk
    exact a.close ctx.s finish_false walk.1 walk.2
  | succ z ih =>
    by_cases hr : r = 0
    · rw [walkQ,ite_eq_left hr] at walk
      exact a.close ctx.s finish_false hr walk
    have nonempty : R.Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro e
      have q := a.count
      rw [e,sum_empty] at q
      exact hr q.symm
    let n := R.max' nonempty
    have top : n ∈ R := max'_mem R nonempty
    have mx : ∀ j ∈ R, j ≤ n := fun j hj => le_max' R j hj
    have bit := selectable ctx.s ctx.c (column_eq ctx.l) (column_len ctx.l ctx.c)
      a.todo a.inj a.on a.count top mx
    rw [walkQ,ite_eq_right hr,fastNat_eq] at walk
    have h := iterate_sound walk bit
    have a' := a.advance ctx safe top mx
    rw [fastNat_eq] at h
    split at h
    next he => exact a'.close ctx.s finish_false (Nat.eq_of_beq_eq_true he) h
    · rw [fastNat_eq] at h
      exact ih a' h

theorem walk_false (ctx : Setting f L H S M k)
    (initial : ∀ n, key S (par ∩ L) n → B.testBit n = true)
    (safe : ∀ n m, key S (par ∩ L) n → key S (par ∩ L) m → 336 ≤ n → m < n →
      (deny n).testBit m = true)
    (finish_false : ∀ A : List ℕ, (∀ j ∈ A, j < 392 ∧ Valid L H (choice (par ∩ L) j)) →
      (A.map (choice (par ∩ L))).toFinset.biUnion Alt.arms = broken L →
      (A.flatMap atoms).length = 6 → finish A = true → False)
    (walk : walkQ finish (flexible (column k)) (column k) deny 6 6 B [] = true) : False := by
  obtain ⟨R,a⟩ := initialBranch ctx.s initial
  exact walk_branch ctx safe finish_false a walk

end TapeRigidity.JD04.Scan
end

end

/- Filters -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


namespace Scan
open FourPlan Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}
variable {n m a b : ℕ} {P : List ℕ} {S : Finset Alt}


variable {M : ℕ → ℕ → ℕ}

lemma codes_on (a : n < 392) : allCodes.testBit n = true := by
  rw [allCodes,Nat.testBit_two_pow_sub_one,decide_eq_true a]

lemma blocked_on (ctx : Setting f L H S M k) (t : LocalCost L H)
    (n m : ℕ) (v : key S (par ∩ L) n) (w : key S (par ∩ L) m)
    (u : 336 ≤ n) (_ : m < n) : (blocked M k n).testBit m = true := by
  have h := v.failed ctx.s u
  have no := comp_exclude (W := fun j => M (first n) (40+j))
    ctx.g ctx.c ctx.l h w.1 (w.valid ctx.s) t rfl
      (fun _ lt => (ctx.cert _ (broken_pair h.1)).2.2 _ (mem_range.mpr lt))
  rw [blocked,Nat.testBit_xor,codes_on w.1,Bool.eq_false_iff.mpr no]
  rfl

lemma unusual (ctx : Setting f L H S M k) (v : key S (par ∩ L) n)
    (off : ¬ (seeds M k (column k) true).testBit n = true) :
    336 ≤ n ∧ ¬ (bothHazard (first n)).testBit k = true := by
  have a := broad_on v.1 (column_eq ctx.l) inter_subset_left (v.valid ctx.s).shape
  change ¬ (broad (column k) &&& carriers M k true).testBit n = true at off
  rw [Nat.testBit_and,a,Bool.true_and] at off
  have u : 336 ≤ n := by
    by_contra! e
    apply off
    rw [carriers,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow_sub_one]
    exact .inl (decide_eq_true e)
  rw [carrier_bit v.1 u] at off
  have h := (ctx.cert _ (broken_pair (v.failed ctx.s u).1)).1 35 (by decide)
  change M (first n) 35 = bothHazard (first n) at h
  change ¬ (M (first n) 35).testBit k = true at off
  exact ⟨u,h ▸ off⟩

lemma narrow_on (ctx : Setting f L H S M k) (no : ¬ LocalCost L H)
    (n m : ℕ) (v : key S (par ∩ L) n) (w : key S (par ∩ L) m)
    (u : 336 ≤ n) (lt : m < n) :
    (narrow (seeds M k (column k) true) n).testBit m = true := by
  unfold narrow
  split
  · exact codes_on w.1
  next off =>
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow]
    by_cases hit : (seeds M k (column k) true).testBit m = true
    · exact .inl hit
    obtain ⟨a,d⟩ := unusual ctx w hit
    have b := (unusual ctx v off).2
    have d₁ := first_of_last w.1 a
    have d₂ := first_of_last v.1 u
    have fail₁ := w.failed ctx.s a
    have fail₂ := v.failed ctx.s u
    have t₁ := ctx.cert _ (broken_pair fail₁.1)
    have t₂ := ctx.cert _ (broken_pair fail₂.1)
    have eq := fail₁.exceptional_lt fail₂ ctx.g ctx.c ctx.l ctx.large (by omega)
      (w.missing ctx.s a no) (v.missing ctx.s u no) d b t₁.1 t₂.1 t₁.2.1 t₂.2.1 ctx.probes
    exact .inr (decide_eq_true (by omega))


end Scan

end TapeRigidity.JD04
end

end

/- Checked -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


namespace Scan
open FourPlan Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}
variable {n m a b : ℕ} {P : List ℕ} {S : Finset Alt}

variable {M : ℕ → ℕ → ℕ} {A : List ℕ}

theorem finish_false (g : State f L H) (c : FourPlan.Core f L) (ep : P.toFinset = par ∩ L)
    (np : P.length = 4)
    (v : ∀ n ∈ A, n < 392 ∧ Valid L H (choice (par ∩ L) n))
    (cover : (A.map (choice (par ∩ L))).toFinset.biUnion Alt.arms = broken L)
    (total : (A.flatMap atoms).length = 6) (t : finish P A = true) : False := by
  have len : (P ++ A.flatMap atoms).length = 10 := by rw [List.length_append,np,total]
  have e : (P ++ A.flatMap atoms).toFinset = L := by
    rw [List.toFinset_append,ep,flatAtoms (par ∩ L),cover]
    exact c.losses.symm
  have hm := rapidCharges_valid g c ep np v len
  have good := Stripe.goodLoss_true g c e len hm
  have exactHit := Stripe.exactLoss_true g c e len hm
  rw [finish,fastNat_eq,quickGood_eq P A v ep np total,good,exactHit] at t
  exact known_false g c ep cover v (by simpa using t)


theorem verify_false (ctx : Setting f L H S M k)
    (checked : inspectPlan M k = true) : False := by
  simp only [inspectPlan, fastNat_eq, Bool.and_eq_true] at checked
  have ep := column_eq ctx.l
  have np := column_len ctx.l ctx.c
  by_cases h : LocalCost L H
  · exact walk_false ctx (fun _ v => seeds_on (t := true) ctx v (iff_of_true rfl h))
      (blocked_on ctx h) (fun _ => finish_false ctx.g ctx.c ep np) checked.1
  · exact walk_false ctx (fun _ v => seeds_on (t := false) ctx v (iff_of_false (by decide) h))
      (narrow_on ctx h) (fun _ => finish_false ctx.g ctx.c ep np) checked.2


end Scan

end TapeRigidity.JD04
end

end

/- Normalize -/
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04

lemma packState {f : ℕ → ℕ} {M : Family} {c : Block → Block} {L : Block}
    (hQ : pts.image f = rowset) (hf : Set.InjOn f (↑pts : Set ℕ))
    (hc : M.card = 175) (dom : M.image c ⊆ pts.powerset)
    (short : ∀ U ∈ M.image c, U.card ≤ 85) (norm : Indexed M c)
    (laws : neutral (M.image c) (label f))
    (lost : L ⊆ rows) (ten : L.card ≤ 10) (fl : JRSeven.flaws f ⊆ L)
    (ret : ∀ i ∈ rows, i ∉ L → row i ∈ M.image c)
    (ab : ∀ i ∈ L, row i ∉ M.image c) : State f L (M.image c) := by
  let H := M.image c
  have inj := no_collision hc dom norm (ten.trans (by decide)) ret
  have count : H.card = 175 := (card_image_of_injOn inj).trans hc
  have recov : Sparse pts H := by
    intro U hu w v pw sw pv sv eq
    obtain ⟨E,e,rfl⟩ := mem_image.mp hu
    apply norm E e w v pw sw pv sv
    intro V hv
    obtain ⟨ne,h⟩ := mem_erase.mp hv
    exact eq _ (mem_erase.mpr ⟨fun d => ne (inj h e d),mem_image_of_mem c h⟩)
  have n : 3 ≤ pts.card := by rw [pcard];decide
  have free := fourFree (card_pos.mp (by omega)) dom (by rw [count,pcard]) (recov.strict n)
  refine ⟨hQ,hf,dom,short,count,recov,free,laws,lost,ten,fl,ret,ab,?_⟩
  · by_contra! kept
    have t := tradeoff (label f) hc dom short norm laws lost ret kept
    have := smallBlank hQ hf
    have := loss_upper L
    omega

lemma lossBound {X Y : Block} (yl : Y ⊆ rows) (large : 165 ≤ X.card)
    (dis : X ⊆ rows \ Y) : Y.card ≤ 10 := by
  have a := large.trans (card_le_card dis)
  have b := card_sdiff_add_card_eq_card yl
  rw [rcard] at b
  omega

variable {f : ℕ → ℕ} {M : Family}
def missing (H : Family) := rows.filter fun i => row i ∉ H

lemma missingDef {i : ℕ} {H : Family} : i ∈ missing H ↔ i ∈ rows ∧ row i ∉ H :=
  mem_filter

lemma labelOfSilent {U : Block} (h : JEight.silent f U) :
    (∑ x ∈ U, label f x) = 0 := by
  funext k
  rw [Finset.sum_apply]
  exact h k

lemma subLaws {c : Block → Block} (n : ∀ s ∈ M, c s ⊆ JRSeven.D ∧ (c s).card ≤ 85)
    (z : ∀ s ∈ M, JEight.silent f (c s)) :
    M.image c ⊆ pts.powerset ∧ (∀ U ∈ M.image c, U.card ≤ 85) ∧
    neutral (M.image c) (label f) := by
  refine ⟨?_,?_,?_⟩
  · intro U hu
    obtain ⟨s,h,rfl⟩ := mem_image.mp hu
    exact mem_powerset.mpr (n s h).1
  · intro U hu
    obtain ⟨s,h,rfl⟩ := mem_image.mp hu
    exact (n s h).2
  · intro U hu
    obtain ⟨s,h,rfl⟩ := mem_image.mp hu
    exact labelOfSilent (z s h)

lemma missedTen (hQ : pts.image f = rowset) (hf : Set.InjOn f (↑pts : Set ℕ))
    (hn : 165 ≤ (rows.filter fun i => ∃ s ∈ M, JEight.matchesAt f i s).card) :
    (missing (M.image (JEight.stand f))).card ≤ 10 := by
  let c := JEight.stand f
  let H := M.image c
  let L := missing H
  have lost : L ⊆ rows := filter_subset _ _
  have haveRow {i : ℕ} (hi : i ∈ rows) {s : Block} (sm : s ∈ M)
      (m : JEight.matchesAt f i s) : row i ∈ H :=
    mem_image.mpr ⟨s,sm,(JEight.canonicalRep hQ hf i hi s m).trans (convertRow i hi).symm⟩
  have ten : L.card ≤ 10 := by
    have sub : (rows.filter fun i => ∃ s ∈ M, JEight.matchesAt f i s) ⊆ rows \ L := by
      intro i hi
      obtain ⟨h,s,sm,m⟩ := mem_filter.mp hi
      exact mem_sdiff.mpr ⟨h,fun r => (missingDef.mp r).2 (haveRow h sm m)⟩
    exact lossBound lost hn sub
  exact ten

lemma allFlaws (hQ : pts.image f = rowset) (hf : Set.InjOn f (↑pts : Set ℕ))
    (hs : M ⊆ (range 169).powerset) :
    JRSeven.flaws f ⊆ missing (M.image (JEight.stand f)) := by
  · intro i hi
    have a := (JEight.flawMatch f i).mp hi
    refine missingDef.mpr ⟨a.1,?_⟩
    intro h
    obtain ⟨s,sm,e⟩ := mem_image.mp h
    apply a.2
    refine ⟨s,hs sm,?_⟩
    have er : JEight.stand f s = JEight.R i := e.trans (convertRow i a.1)
    exact match_of_eq hQ hf a.1 er


lemma normalize (f : ℕ → ℕ) (hQ : pts.image f = rowset)
    (hf : Set.InjOn f (↑pts : Set ℕ)) (M : Family) (hs : M ⊆ (range 169).powerset)
    (hc : M.card = 175)
    (hn : 165 ≤ (rows.filter fun i => ∃ s ∈ M, JEight.matchesAt f i s).card)
    (hr : JEight.actual rowset M) :
    ∃ L H, State f L H := by
  classical
  obtain ⟨dom,short,laws⟩ := subLaws (JEight.canonicalNorm f M)
    (JEight.canonicalSilent hQ hf hs)
  let c := JEight.stand f
  let H := M.image c
  let L := missing H
  have ret : ∀ i ∈ rows, i ∉ L → row i ∈ H := by
    intro i hi ih
    by_contra n
    exact ih (missingDef.mpr ⟨hi,n⟩)
  exact ⟨L,H,packState hQ hf hc dom short (indexed hQ hf hr) laws
    (show L ⊆ rows from filter_subset _ _) (missedTen hQ hf hn) (allFlaws hQ hf hs)
    ret (fun _ h => (missingDef.mp h).2)⟩

end TapeRigidity.JD04
end

end

/- Close -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


open FourPlan Wide

theorem reduceParents {f : ℕ → ℕ} {L : Block} {H : Family}
    (g : State f L H) (small : 2 ≤ (par ∩ L).card → (par ∩ L).card ≤ 3 → False)
    (D : ℕ → ℕ → ℕ) (cert : ∀ i ∈ pairs, Certified D i)
    (probe : ProbePairs D)
    (checks : ∀ k ∈ Ico 3654 24129, Scan.inspectPlan D k = true) : False := by
  obtain ⟨p,hp,lp⟩ := g.parentLoss
  by_cases lo : 2 ≤ (par ∩ L).card
  · obtain ⟨ten,_,_,_,_,brokenMany⟩ := manySplit g lo
    have budget := Reg.budget L
    have hi : (par ∩ L).card ≤ 4 := by omega
    have m : (par ∩ L).card = 4 := by
      by_contra h
      exact small lo (by omega)
    obtain ⟨S,s⟩ := FourPlan.plan g m
    obtain ⟨k,l,_,_,eq⟩ := indexOf lo hi
    have hk := eq.mp m
    exact Scan.verify_false ⟨g,FourPlan.core g m,s,l,hk,cert,probe⟩
      (checks k (mem_Ico.mpr ⟨hk,l.small⟩))
  · refine oneParent g hp lp (fun q hq lq => ?_)
    exact card_le_one.mp (show (par ∩ L).card ≤ 1 by omega) _
      (mem_inter.mpr ⟨hq,lq⟩) _ (mem_inter.mpr ⟨hp,lp⟩)

lemma retainedLowerBound {S : Finset ℕ} {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    (h : 165 ≤ (S.filter p).card) (imp : ∀ i, p i → q i) : 165 ≤ (S.filter q).card := by
  refine le_trans h (card_le_card (fun i hi => ?_))
  obtain ⟨k,t⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨k,imp i t⟩


end TapeRigidity.JD04
end

end
