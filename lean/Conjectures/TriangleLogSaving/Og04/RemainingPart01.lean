import Conjectures.TriangleLogSaving.Og04.Sparse
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Complete
import Conjectures.TriangleLogSaving.Og04.Walk
import Conjectures.TriangleLogSaving.Og04.Leaf
import Conjectures.TriangleLogSaving.Og04.Finish
import Conjectures.TriangleLogSaving.Og04.RowControl
import Conjectures.TriangleLogSaving.Og04.LocalReadings
import Conjectures.TriangleLogSaving.Og04.Relabel
import Conjectures.TriangleLogSaving.Og04.Packing

/- Specialization of JD04, RemainingPart01 (wcwishson). Only the recovery-dependent
   arguments change. The original finite certificates are imported unchanged. -/

section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04.Scan
open FourPlan Wide
variable {f : ℕ → ℕ} {L R : Block} {H : Family} {S : Finset Alt}
  {M : ℕ → ℕ → ℕ} {k n m B r z : ℕ} {A : List ℕ}
  {deny : ℕ → ℕ} {finish : List ℕ → Bool}

lemma Branch.advance_tests (a : Branch L S A R B r) (ctx : TestSetting f L H S M k)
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
    have x := step_on_tests ctx v w (fun e => ne (a.inj rm top e.symm)) lt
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

lemma walk_branch_tests (ctx : TestSetting f L H S M k)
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
    have a' := a.advance_tests ctx safe top mx
    rw [fastNat_eq] at h
    split at h
    next he => exact a'.close ctx.s finish_false (Nat.eq_of_beq_eq_true he) h
    · rw [fastNat_eq] at h
      exact ih a' h

theorem walk_false_tests (ctx : TestSetting f L H S M k)
    (initial : ∀ n, key S (par ∩ L) n → B.testBit n = true)
    (safe : ∀ n m, key S (par ∩ L) n → key S (par ∩ L) m → 336 ≤ n → m < n →
      (deny n).testBit m = true)
    (finish_false : ∀ A : List ℕ, (∀ j ∈ A, j < 392 ∧ Valid L H (choice (par ∩ L) j)) →
      (A.map (choice (par ∩ L))).toFinset.biUnion Alt.arms = broken L →
      (A.flatMap atoms).length = 6 → finish A = true → False)
    (walk : walkQ finish (flexible (column k)) (column k) deny 6 6 B [] = true) : False := by
  obtain ⟨R,a⟩ := initialBranch ctx.s initial
  exact walk_branch_tests ctx safe finish_false a walk

end TapeRigidity.JD04.Scan
end
end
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

lemma blocked_on_tests (ctx : TestSetting f L H S M k) (t : LocalCost L H)
    (n m : ℕ) (v : key S (par ∩ L) n) (w : key S (par ∩ L) m)
    (u : 336 ≤ n) (_ : m < n) : (blocked M k n).testBit m = true := by
  have h := v.failed ctx.s u
  have no := comp_exclude_tests (W := fun j => M (first n) (40+j))
    ctx.g ctx.c ctx.l h w.1 (w.valid ctx.s) t rfl
      (fun _ lt => (ctx.cert _ (broken_pair h.1)).2.2 _ (mem_range.mpr lt))
  rw [blocked,Nat.testBit_xor,codes_on w.1,Bool.eq_false_iff.mpr no]
  rfl

lemma unusual_tests (ctx : TestSetting f L H S M k) (v : key S (par ∩ L) n)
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

lemma narrow_on_tests (ctx : TestSetting f L H S M k) (no : ¬ LocalCost L H)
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
    obtain ⟨a,d⟩ := unusual_tests ctx w hit
    have b := (unusual_tests ctx v off).2
    have d₁ := first_of_last w.1 a
    have d₂ := first_of_last v.1 u
    have fail₁ := w.failed ctx.s a
    have fail₂ := v.failed ctx.s u
    have t₁ := ctx.cert _ (broken_pair fail₁.1)
    have t₂ := ctx.cert _ (broken_pair fail₂.1)
    have eq := fail₁.exceptional_lt_tests fail₂ ctx.g ctx.c ctx.l ctx.large (by omega)
      (w.missing ctx.s a no) (v.missing ctx.s u no) d b t₁.1 t₂.1 t₁.2.1 t₂.2.1 ctx.probes
    exact .inr (decide_eq_true (by omega))

end Scan
end TapeRigidity.JD04
end
end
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

theorem finish_false_tests (g : TestState f L H) (c : FourPlan.Core f L) (ep : P.toFinset = par ∩ L)
    (np : P.length = 4)
    (v : ∀ n ∈ A, n < 392 ∧ Valid L H (choice (par ∩ L) n))
    (cover : (A.map (choice (par ∩ L))).toFinset.biUnion Alt.arms = broken L)
    (total : (A.flatMap atoms).length = 6) (t : finish P A = true) : False := by
  have len : (P ++ A.flatMap atoms).length = 10 := by rw [List.length_append,np,total]
  have e : (P ++ A.flatMap atoms).toFinset = L := by
    rw [List.toFinset_append,ep,flatAtoms (par ∩ L),cover]
    exact c.losses.symm
  have hm := rapidCharges_valid_tests g c ep np v len
  have good := Stripe.goodLoss_true_tests g c e len hm
  have exactHit := Stripe.exactLoss_true_tests g c e len hm
  rw [finish,fastNat_eq,quickGood_eq P A v ep np total,good,exactHit] at t
  exact known_false_tests g c ep cover v (by simpa using t)

theorem verify_false_tests (ctx : TestSetting f L H S M k)
    (checked : inspectPlan M k = true) : False := by
  simp only [inspectPlan, fastNat_eq, Bool.and_eq_true] at checked
  have ep := column_eq ctx.l
  have np := column_len ctx.l ctx.c
  by_cases h : LocalCost L H
  · exact walk_false_tests ctx (fun _ v => seeds_on_tests (t := true) ctx v (iff_of_true rfl h))
      (blocked_on_tests ctx h) (fun _ => finish_false_tests ctx.g ctx.c ep np) checked.1
  · exact walk_false_tests ctx (fun _ v => seeds_on_tests (t := false) ctx v (iff_of_false (by decide) h))
      (narrow_on_tests ctx h) (fun _ => finish_false_tests ctx.g ctx.c ep np) checked.2

end Scan
end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04

lemma packState_tests {f : ℕ → ℕ} {M : Family} {c : Block → Block} {L : Block}
    (hQ : pts.image f = rowset) (hf : Set.InjOn f (↑pts : Set ℕ))
    (hc : M.card = 175) (dom : M.image c ⊆ pts.powerset)
    (short : ∀ U ∈ M.image c, U.card ≤ 85) (norm : OGWitness.Indexed M c)
    (laws : neutral (M.image c) (label f))
    (lost : L ⊆ rows) (ten : L.card ≤ 10) (fl : JRSeven.flaws f ⊆ L)
    (ret : ∀ i ∈ rows, i ∉ L → row i ∈ M.image c)
    (ab : ∀ i ∈ L, row i ∉ M.image c) : TestState f L (M.image c) := by
  let H := M.image c
  have inj := OGWitness.no_collision hc dom norm (ten.trans (by decide)) ret
  have count : H.card = 175 := (card_image_of_injOn inj).trans hc
  have recov : OGWitness.Sparse pts H := by
    intro U hu w v test eq
    obtain ⟨E,e,rfl⟩ := mem_image.mp hu
    apply norm E e w v test
    intro V hv
    obtain ⟨ne,h⟩ := mem_erase.mp hv
    exact eq _ (mem_erase.mpr ⟨fun d => ne (inj h e d),mem_image_of_mem c h⟩)
  have n : 3 ≤ pts.card := by rw [pcard];decide
  have free := fourFree (card_pos.mp (by omega)) dom (by rw [count,pcard]) (recov.strict n)
  refine ⟨hQ,hf,dom,short,count,recov,free,laws,lost,ten,fl,ret,ab,?_⟩
  · by_contra! kept
    have t := OGWitness.tradeoff (label f) hc dom short norm laws lost ret kept
    have := smallBlank hQ hf
    have := loss_upper L
    omega

variable {f : ℕ → ℕ} {M : Family}

lemma normalize_tests (f : ℕ → ℕ) (hQ : pts.image f = rowset)
    (hf : Set.InjOn f (↑pts : Set ℕ)) (M : Family) (hs : M ⊆ (range 169).powerset)
    (hc : M.card = 175)
    (hn : 165 ≤ (rows.filter fun i => ∃ s ∈ M, JEight.matchesAt f i s).card)
    (hr : OGWitness.Actual rowset M) :
    ∃ L H, TestState f L H := by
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
  exact ⟨L,H,packState_tests hQ hf hc dom short (OGWitness.JD04.indexed hQ hf hr) laws
    (show L ⊆ rows from filter_subset _ _) (missedTen hQ hf hn) (allFlaws hQ hf hs)
    ret (fun _ h => (missingDef.mp h).2)⟩

end TapeRigidity.JD04
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04
open FourPlan Wide

theorem reduceParents_tests {f : ℕ → ℕ} {L : Block} {H : Family}
    (g : TestState f L H) (small : 2 ≤ (par ∩ L).card → (par ∩ L).card ≤ 3 → False)
    (D : ℕ → ℕ → ℕ) (cert : ∀ i ∈ pairs, Certified D i)
    (probe : ProbePairs D)
    (checks : ∀ k ∈ Ico 3654 24129, Scan.inspectPlan D k = true) : False := by
  obtain ⟨p,hp,lp⟩ := g.parentLoss
  by_cases lo : 2 ≤ (par ∩ L).card
  · obtain ⟨ten,_,_,_,_,brokenMany⟩ := manySplit_tests g lo
    have budget := Reg.budget L
    have hi : (par ∩ L).card ≤ 4 := by omega
    have m : (par ∩ L).card = 4 := by
      by_contra h
      exact small lo (by omega)
    obtain ⟨S,s⟩ := FourPlan.plan_tests g m
    obtain ⟨k,l,_,_,eq⟩ := indexOf lo hi
    have hk := eq.mp m
    exact Scan.verify_false_tests ⟨g,FourPlan.core_tests g m,s,l,hk,cert,probe⟩
      (checks k (mem_Ico.mpr ⟨hk,l.small⟩))
  · refine oneParent_tests g hp lp (fun q hq lq => ?_)
    exact card_le_one.mp (show (par ∩ L).card ≤ 1 by omega) _
      (mem_inter.mpr ⟨hq,lq⟩) _ (mem_inter.mpr ⟨hp,lp⟩)

end TapeRigidity.JD04
end
end
