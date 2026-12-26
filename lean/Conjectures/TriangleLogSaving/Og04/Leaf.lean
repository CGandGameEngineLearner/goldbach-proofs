import Conjectures.TriangleLogSaving.Og04.Sparse
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Complete
import Conjectures.TriangleLogSaving.Og04.Certified
import Conjectures.TriangleLogSaving.Og04.RowControl
import Conjectures.TriangleLogSaving.Og04.FourPlan
import Conjectures.TriangleLogSaving.Og04.ScalarCover
import Conjectures.TriangleLogSaving.Og04.CertifiedPart01

/- Specialization of JD04, Leaf (wcwishson). Only the recovery-dependent
   arguments change. The original finite certificates are imported unchanged. -/

section
noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Stripe
open JG11
variable {f : ℕ → ℕ} {L : Block} {H : Family} {l : List ℕ} {M : ℕ}

lemma loss_nodup_tests (g : TestState f L H) (c : FourPlan.Core f L) (e : l.toFinset = L)
    (n : l.length = 10) : l.Nodup := by
  have h : l.toFinset.card = l.length := by
    rw [e,n]
    exact (manySplit_tests g (by rw [c.m];decide)).1
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset ℕ))).mp h

lemma actual_digit_tests (g : TestState f L H) (c : FourPlan.Core f L) (e : l.toFinset = L)
    (n : l.length = 10) {j : ℕ} (hj : j < 14) (k : ℕ) :
    dig (fields 0 l) (1024*j + assignment f l k) = reading f L j k := by
  rw [← e]
  exact field_digit (assignment_bound f n k) hj (by omega) (e.symm ▸ g.lost)
    (loss_nodup_tests g c e n) (fun i hi => by simpa using assignment_spec f l k i hi)

lemma valid_bit_tests (g : TestState f L H) (c : FourPlan.Core f L) (e : l.toFinset = L)
    (n : l.length = 10) (hm : ∀ k, M.testBit (assignment f l k) = true) (k : ℕ) :
    (valid (fields 0 l) M).testBit (assignment f l k) = true := by
  have h (j : ℕ) (hj : j < 7) :
      (fields 0 l).testBit (1024*j+assignment f l k) = false := by
    have h' := actual_digit_tests g c e n (show j < 14 by omega) k
    rw [zero_reading_tests g c.su hj,dig] at h'
    split at h'
    · simp at h'
    next hn => exact Bool.eq_false_iff.mpr hn
  rw [valid,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_and,no_veto h,hm,one,
    Nat.testBit_two_pow_sub_one,decide_eq_true (assignment_bound f n k)]
  rfl

theorem goodLoss_true_tests (g : TestState f L H) (c : FourPlan.Core f L) (e : l.toFinset = L)
    (n : l.length = 10) (hm : ∀ k, M.testBit (assignment f l k) = true) :
    goodLoss l M = true := by
  have h := valid_bit_tests g c e n hm
  simp only [goodLoss,Bool.and_eq_true,bne_iff_ne]
  refine ⟨bit_nz (h 0),support_ok ?_ ?_⟩
  · intro j hj
    have lj : j < l.length := by omega
    have mem : l[j] ∈ L := by rw [← e,List.mem_toFinset]; exact List.getElem_mem _
    obtain ⟨k,hk⟩ := nz_coord (c.br _ (mem_image_of_mem owner mem))
    apply bit_nz (a := assignment f l k)
    rw [Nat.testBit_and,h,perm_spec (assignment_bound f n k) hj,(assignment_spec f l k j lj).mpr hk]
    rfl
  · intro j hj
    obtain ⟨k,hk⟩ := nz_coord (lit_reading_tests g c hj)
    rw [← actual_digit_tests g c e n (show 7+j < 14 by omega),dig] at hk
    apply bit_nz (a := assignment f l k)
    rw [Nat.testBit_and,h,Nat.testBit_shiftRight]
    split at hk
    next h' => rw [h'];rfl
    exact (hk rfl).elim

end TapeRigidity.JD04.Stripe
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Stripe
open JG11
variable {f : ℕ → ℕ} {L : Block} {H : Family} {l : List ℕ} {M : ℕ}

lemma lift_eq_tests (g : TestState f L H) (c : FourPlan.Core f L) {a s k : ℕ}
    (ha : a < 1024) (size : s + l.length ≤ 10) (sub : l.toFinset ⊆ L)
    (ha' : ∀ i, ∀ hi : i < l.length, a.testBit (s+i) = true ↔ charge f l[i] k ≠ 0) :
    liftWord (2^a) s l = mix (takeRow (colored f k)) l := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    have hl : i ∈ L := sub (by simp)
    have p := g.lost hl
    have size' : s+1+l.length ≤ 10 := by simp only [List.length_cons] at size; omega
    have tail : l.toFinset ⊆ L := fun x h => sub (by simpa using Or.inr h : x ∈ (i :: l).toFinset)
    have t (x : ℕ) (hx : x < l.length) :
        a.testBit (s+1+x) = true ↔ charge f l[x] k ≠ 0 := by
      have e := ha' (x+1) (by simp [hx])
      rw [show s+1+x = s+(x+1) by omega]
      exact e
    have m : a.testBit s = true ↔ charge f i k ≠ 0 := ha' 0 (by simp)
    rw [liftWord,ih size' tail t,selector_power ha (by omega),value_checked _ p]
    change _ = takeRow (colored f k) i ^^^ mix (takeRow (colored f k)) l
    have e : ((colored f k ∩ row i).card : K) = charge f i k :=
      (color_row f k p).trans (congrFun (row_charge_tests g c.su hl) k)
    rw [takeRow,e]
    by_cases h : charge f i k = 0
    · have hs := Bool.eq_false_iff.mpr (mt m.mp (not_not.mpr h))
      rw [hs,ite_eq_left h]
      rfl
    rw [m.mpr h,ite_eq_right h]
    rfl

lemma lift_actual_tests (g : TestState f L H) (c : FourPlan.Core f L) (e : l.toFinset = L)
    (n : l.length = 10) (k : ℕ) :
    liftWord (2 ^ assignment f l k) 0 l = pack (colored f k) ^^^ adjust (colored f k) := by
  rw [lift_eq_tests g c (a := assignment f l k) (k := k) (assignment_bound f n k)
    (by omega) (by rw [e]) (fun i hi => by simpa using assignment_spec f l k i hi)]
  apply dig_ext
  intro j
  rw [mix_digit _ _ (loss_nodup_tests g c e n),e,← reconstructed_tests g c.su,Finset.sum_apply]
  exact sum_congr rfl (fun i hi => row_select_tests g c.su hi j k)

lemma choose_actual_tests (g : TestState f L H) (c : FourPlan.Core f L) (e : l.toFinset = L)
    (n : l.length = 10) (hm : ∀ k, M.testBit (assignment f l k) = true)
    (k : ℕ) {p : ℕ → ℕ → Bool} (yes : p (2 ^ assignment f l k) (pack (colored f k)) = true) :
    choose l (valid (fields 0 l) M) p = true := by
  unfold choose
  apply visit_yes (valid_bit_tests g c e n hm k)
  simp only [lift_actual_tests g c e n,Bool.or_eq_true]
  rw [adjust]
  split
  · exact Or.inr (by simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] using yes)
  exact Or.inl (by simpa only [Nat.xor_zero] using yes)

lemma pair_support_tests (g : TestState f L H) (c : FourPlan.Core f L) (e : l.toFinset = L)
    (n : l.length = 10) :
    supports (fields 0 l) (2 ^ assignment f l 0 ||| 2 ^ assignment f l 1) = true := by
  apply support_ok
  · intro j hj
    have lj : j < l.length := by omega
    have mem : l[j] ∈ L := by rw [← e,List.mem_toFinset]; exact List.getElem_mem _
    have h := both_dark (c.br _ (mem_image_of_mem owner mem))
    rcases h with h|h
    · apply both_hit (f := f) (l := l) (j := 0) (.inl rfl)
      rw [perm_spec (assignment_bound f n 0) hj]
      exact (assignment_spec f l 0 j lj).mpr h
    · apply both_hit (f := f) (l := l) (j := 1) (.inr rfl)
      rw [perm_spec (assignment_bound f n 1) hj]
      exact (assignment_spec f l 1 j lj).mpr h
  · intro j hj
    have t (k : ℕ) (nz : label f (spare j) k ≠ 0) :
        (fields 0 l >>> (1024*(7+j))).testBit (assignment f l k) = true := by
      have h := actual_digit_tests g c e n (show 7+j < 14 by omega) k
      have r : reading f L (7+j) = label f (spare j) := by
        refine Eq.trans ?_ (spare_reconstruct_tests g c.su j hj)
        apply sum_congr rfl
        intro i hi
        rw [(tag14_checked i (g.lost hi)).2.2 _ (mem_range.mpr hj)]
        rfl
      rw [r,dig] at h
      rw [Nat.testBit_shiftRight]
      split at h
      next z => exact z
      exact (nz h.symm).elim
    rcases both_dark (spare_lit c j hj) with h|h
    · exact both_hit (.inl rfl) (t _ h)
    · exact both_hit (.inr rfl) (t _ h)

theorem exactLoss_true_tests (g : TestState f L H) (c : FourPlan.Core f L) (e : l.toFinset = L)
    (n : l.length = 10) (hm : ∀ k, M.testBit (assignment f l k) = true) :
    exactLoss l M = true := by
  unfold exactLoss
  apply choose_actual_tests g c e n hm 0
  have w (k : ℕ) : weight (pack (colored f k)) = (RGTwo.stripe k).card :=
    (weight_mask (color_admissible_tests g k).1 (pack_spec _)).trans (color_card_tests g k)
  rw [w,stripe_sizes.1]
  simp only [beq_self_eq_true,Bool.true_and]
  apply choose_actual_tests g c e n hm 1
  have wi : weight (pack (colored f 0) &&& pack (colored f 1)) = 43 := by
    refine (weight_mask (X := colored f 0 ∩ colored f 1)
      (inter_subset_left.trans (color_admissible_tests g 0).1) ?_).trans (color_both_tests g)
    intro i
    rw [Nat.testBit_and,Bool.and_eq_true,pack_spec,pack_spec,mem_inter]
  rw [w,stripe_sizes.2.1,wi,free_cover c,pair_support_tests g c e n]
  simp

end TapeRigidity.JD04.Stripe
end
end
section
noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.FourPlan
open Wide Wide.Scalar
namespace Post
variable {f : ℕ → ℕ} {L K B U X : Block} {H : Family}
  {i j x v p : ℕ} {s : Bool} {z : Case} {es : List Alt} {D : Script}

lemma stopped_tests (g : TestState f L H) (c : Core f L) (az : Actual L H z)
    (u : U ∈ H) (wide : IsWide U) (side : X = U ∨ X = pts \ U)
    (n : bits v ⊆ pts \ X) (xg : gap p ∈ X)
    (h : stops z.2 v p) :
    ∃ r ∈ carrierRows L, gap p ∈ row r ∧ row r ⊆ X := by
  obtain ⟨a,ha,hp,no,ck⟩ := h
  have vld := az.ok a ha
  have split := vld.split.resolve_right (fun r => no ⟨r.1,r.2.1⟩)
  obtain ⟨j,hj,ej,W,w,_,loc,wj,_,act⟩ := split p hp
  rw [ej] at act
  have b := vld.sub hj
  have pj := broken_pair b
  have eq : pivot (Matching.other j) = gap p := congrArg gap ej
  obtain ⟨pk,eo,_⟩ := Matching.otherData pj
  obtain ⟨pv,t⟩ := ck _ hj ej
  have hit := (Matching.split pj ej act loc).1
  have gone {y : ℕ} (k : v.testBit y = true) : y ∉ X := by
    intro hy
    have dom := (side_data_tests g c.su u wide side).1
    exact (mem_sdiff.mp (n (bits_mem.mpr ⟨dom hy,k⟩))).2 hy
  rw [← eq] at hit xg ⊢
  exact blocked_gap_tests g c.su u wide side pj pk (Matching.otherKept c.su b) eo.symm
    w loc wj hit xg (gone pv) (gone t)

lemma cover_tests (g : TestState f L H) (c : Core f L) (az : Actual L H z)
    (mi : Miss L H i) (t : Tagged L H i s U)
    (n : bits v ⊆ pts \ face pts U (pivot i))
    (clear : canStay v corners = 0) (q : limits z B (anchor i s) v) :
    let Y := face pts U (pivot i)
    ∀ x ∈ Y, (∃ p ∈ B, x = gap p) ∨
      ∃ r ∈ visible z.1 B (anchor i s) v, r ∈ carrierRows L ∧ x ∈ row r ∧ row r ⊆ Y := by
  let Y := face pts U (pivot i)
  let A := visible z.1 B (anchor i s) v
  have side := face_eq U (pivot i)
  obtain ⟨dom,onX,_⟩ := side_data_tests g c.su t.mem t.wide side
  have anchored {x : ℕ} (a : (anchor i s).testBit x = true) :
      ∃ r ∈ A, r ∈ carrierRows L ∧ x ∈ row r ∧ row r ⊆ Y := by
    obtain ⟨kb,kp⟩ := mi.keep c.su
    have pos := t.pos
    rw [anchorRow (broken_pair mi.1)] at pos
    have parA := anchorPar (broken_pair mi.1) s
    have ca : anchorIndex i s ∈ carrierRows L := mem_carrierRows.mpr (.inl ⟨parA,anchorKept kb kp s⟩)
    refine ⟨anchorIndex i s,mem_filter.mpr ⟨in_plain az.parEq n ca pos,?_⟩,ca,asRow.mpr a,pos⟩
    exact fun r => (mem_range.mp parA).not_ge (mem_Ico.mp r.1).1
  dsimp only
  intro x hx
  have take (z : ∃ r ∈ carrierRows L, x ∈ row r ∧ row r ⊆ Y) :
      (∃ p ∈ B, x = gap p) ∨ ∃ r ∈ A, r ∈ carrierRows L ∧ x ∈ row r ∧ row r ⊆ Y := by
    obtain ⟨r,hr,xr,m⟩ := z
    by_cases skip : redundant B (anchor i s) r
    · rw [pair_row skip.1,mem_insert,mem_singleton] at xr
      rcases xr with e|e
      · exact .inl ⟨base r,skip.2.1,e⟩
      · exact .inr (anchored (e.symm ▸ skip.2.2))
    · exact .inr ⟨r,mem_filter.mpr ⟨in_plain az.parEq n hr m,skip⟩,hr,xr,m⟩
  rcases onX x hx with ⟨p,hp,rfl⟩|⟨p,r,y,rx,ry⟩|⟨e,m,hit,w,_⟩
  · rcases q p (az.parEq ▸ hp) with b|b|b|b
    · exact .inl ⟨p,b,rfl⟩
    · exact ((mem_sdiff.mp (n (bits_mem.mpr ⟨dom hx,b⟩))).2 hx).elim
    · exact .inr (anchored b)
    · exact take (stopped_tests g c az t.mem t.wide side n hx b)
  · exact take ⟨r,y.carrier,rx,ry⟩
  · have k := still_there m (seed := v)
      (disjoint_left.mpr fun _ y z => (mem_sdiff.mp (n z)).2 (w y)) hit
    rw [clear,(bits_empty 0).mpr (by decide)] at k
    exact (notMem_empty _ k).elim

end Post
end TapeRigidity.JD04.FourPlan
end
end
section
noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.FourPlan
open Wide Wide.Scalar
variable {f : ℕ → ℕ} {L U V : Block} {H : Family} {p q : ℕ}

lemma LocalCost.notControlled_tests (g : TestState f L H) (a : LocalCost L H)
    (u : U ∈ H) (n : Fresh L U) (w : IsWide U) (k : Controlled L U) : False := by
  obtain ⟨W,Z,h,b,⟨r,hr,s⟩,out,sz,all,dep⟩ := a
  have uz : U ∉ Z := by
    intro e
    obtain ⟨r,hr,s⟩ := (all _ e).2.2
    exact w r hr s
  have eq := uniqueModulo_tests g (sz.trans (by decide)) (fun X h => ⟨(all _ h).1,(all _ h).2.1⟩)
    u h n b uz out k.modulo (dep.modulo (Subset.refl _))
  exact w r hr (eq.symm ▸ s)

namespace Post
variable {z : Case} {D E : Script}

lemma pick_tests (g : TestState f L H) (c : Core f L) (az : Actual L H z)
    (k : carries z D) : ∃ U, Tag L H D U := by
  obtain ⟨U,V,u,v,_⟩ := (az.miss k.1).tags_tests g c.su
  unfold Tag
  cases D.dir
  · exact ⟨U,u⟩
  · exact ⟨V,v⟩

lemma pickedCover_tests (g : TestState f L H) (c : Core f L) (az : Actual L H z)
    (k : carries z D) (t : Tag L H D U) :
    let Y := face pts U (pivot D.arm)
    ∀ x ∈ Y, (∃ p ∈ D.free, x = gap p) ∨
      ∃ r ∈ pool z D, r ∈ carrierRows L ∧ x ∈ row r ∧ row r ⊆ Y :=
  cover_tests g c az (az.miss k.1) t (mask_sub_tests g c.su az.parEq t D.steps) k.2.2.1 k.2.2.2

lemma quietSound_tests (g : TestState f L H) (c : Core f L) (az : Actual L H z)
    (k : quiet z D) (t : Tag L H D U) : Controlled L U := by
  obtain ⟨kc,few,e⟩ := k
  have cv := pickedCover_tests g c az kc t
  have sub := kc.2.1.trans az.parEq.symm.subset
  have side := face_eq U (pivot D.arm)
  rcases e with ⟨_,sep,cnt⟩|⟨pi,ow,live,sep,cnt⟩
  · exact controlledWithin_tests g c.su c.br t.mem side (sep_rows sep) sub cv few cnt
  have keep : D.omitRow ∉ L :=
    wideKid_kept c.su (mem_wideKids.mpr ⟨pair_kid pi,(mem_inter.mp
      (az.parEq.symm ▸ ow : owner D.omitRow ∈ par ∩ L)).2⟩)
  refine drop_pair_tests g c.su c.br t.mem side pi keep (sep_rows sep) cnt sub few ?_ ?_
  · intro a
    rw [az.table]
    exact live.resolve_left a.ne_empty
  · intro x hx
    rcases cv x hx with y|⟨r,m,h,rx,w⟩
    · exact .inr (.inl y)
    by_cases eq : r = D.omitRow
    · exact .inl (eq ▸ rx)
    · exact .inr (.inr ⟨r,mem_erase.mpr ⟨eq,m⟩,h,rx,w⟩)

lemma pairSound_tests (g : TestState f L H) (c : Core f L) (az : Actual L H z) (lc : LocalCost L H)
    (ne : p ≠ q) (k : onePair z D p q) (t : Tag L H D U) : GapPair L U p q := by
  obtain ⟨kc,eq,sep⟩ := k
  have cv := pickedCover_tests g c az kc t
  have sub := kc.2.1.trans az.parEq.symm.subset
  have m : D.free.card ≤ 2 := by rw [eq]; exact (card_insert_le _ _).trans (by simp)
  have a := pairWithin_tests g c.su c.br t.mem (face_eq U (pivot D.arm))
    (sep_rows sep) sub cv m ne (.inl eq)
  rcases a with y|y|⟨r,m,y⟩
  · exact (lc.notShort_tests g t.mem t.fresh t.wide y).elim
  · exact (lc.notZero_tests g c t.mem t.fresh t.wide y).elim
  · exact mem_singleton.mp m ▸ y

lemma different_tests (g : TestState f L H) (c : Core f L) (az : Actual L H z)
    (t : Tag L H D U) (u : Tag L H E V) (k : conflict z D E) : U ≠ V := by
  intro e
  subst V
  have p : bits (seed D) ⊆ face pts U (pivot D.arm) := t.pos
  have q : bits (seed E) ⊆ face pts U (pivot E.arm) := u.pos
  have n : bits (neg z D) ⊆ pts \ face pts U (pivot D.arm) := mask_sub_tests g c.su az.parEq t D.steps
  have m : bits (neg z E) ⊆ pts \ face pts U (pivot E.arm) := mask_sub_tests g c.su az.parEq u E.steps
  have op := opposite (mem_powerset.mp (g.dom t.mem))
  rcases face_eq U (pivot D.arm) with a|a <;>
    rcases face_eq U (pivot E.arm) with b|b <;> rw [a] at p n <;> rw [b] at q m
  · exact k.1.elim (fun h => clash h p m) (fun h => clash h q n)
  · rw [op] at m
    exact k.2.elim (fun h => clash h p q) (fun h => clash h n (by rw [op];exact m))
  · rw [op] at n
    exact k.2.elim (fun h => clash h p (by rw [op];exact q)) (fun h => clash h n m)
  · exact k.1.elim (fun h => clash h p m) (fun h => clash h q n)

lemma refute_tests (g : TestState f L H) (c : Core f L) (az : Actual L H z)
    (ticket : Ticket) (ck : accepted z ticket = true) : False := by
  cases ticket with
  | single D =>
    rw [accepted,decide_eq_true_eq] at ck
    obtain ⟨U,t⟩ := pick_tests g c az ck.2.1
    exact (az.cost ck.1).notControlled_tests g t.mem t.fresh t.wide (quietSound_tests g c az ck.2 t)
  | two D E =>
    rw [accepted,decide_eq_true_eq] at ck
    obtain ⟨a,b,k⟩ := ck
    obtain ⟨U,t⟩ := pick_tests g c az a.1
    obtain ⟨V,u⟩ := pick_tests g c az b.1
    exact different_tests g c az t u k (uniqueControlled_tests g t.mem u.mem t.fresh u.fresh
      (quietSound_tests g c az a t) (quietSound_tests g c az b u))
  | shared p q D E =>
    rw [accepted,decide_eq_true_eq] at ck
    obtain ⟨lc,ne,a,b,k⟩ := ck
    have charge := az.cost lc
    obtain ⟨U,t⟩ := pick_tests g c az a.1
    obtain ⟨V,u⟩ := pick_tests g c az b.1
    exact different_tests g c az t u k (charge.samePair_tests g c t.mem t.fresh t.wide
      (pairSound_tests g c az charge ne a t) u.mem u.fresh u.wide (pairSound_tests g c az charge ne b u))

lemma sound_tests (g : TestState f L H) (c : Core f L) {zs : List Case} {ts : List Ticket}
    (ok : verify zs ts = true) (mem : z ∈ zs) (az : Actual L H z) : False := by
  induction zs generalizing ts with
  | nil => simp at mem
  | cons a tail ih =>
    cases ts with
    | nil => simp [verify] at ok
    | cons t ts =>
      rw [verify,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with rfl|h
      · exact refute_tests g c az t ok.1
      · exact ih ok.2 h

end Post
end TapeRigidity.JD04.FourPlan
end
end
section
noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.FourPlan

theorem scalarFour_tests {f : ℕ → ℕ} {L : Block} {H : Family} (g : TestState f L H)
    (m : (par ∩ L).card = 4) (q : ∃ z ∈ finalCases, par ∩ L = z.1 ∧
      (∀ a ∈ z.2, Valid L H a) ∧ L = z.1 ∪ z.2.toFinset.biUnion Alt.arms) : False := by
  obtain ⟨z,i,k,h,e⟩ := q
  rw [← Post.partitionCases,List.mem_flatMap] at i
  obtain ⟨j,hj,mem⟩ := i
  exact Post.sound_tests g (core_tests g m) (Post.checked j hj) mem ⟨k,h,e⟩

end TapeRigidity.JD04.FourPlan
end
end
section
noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.Scan
open FourPlan
variable {f : ℕ → ℕ} {L : Block} {H : Family} {P A : List ℕ}

theorem known_false_tests (g : TestState f L H) (c : FourPlan.Core f L) (ep : P.toFinset = par ∩ L)
    (ea : (A.map (choice (par ∩ L))).toFinset.biUnion FourPlan.Alt.arms = broken L)
    (v : ∀ n ∈ A, n < 392 ∧ FourPlan.Valid L H (choice (par ∩ L) n))
    (kn : known P A = true) : False := by
  unfold known at kn
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp kn)
  have hp : bitmap u.1 = bitmap P := congrArg Prod.fst eq
  have ha : bitmap u.2 = bitmap A := congrArg Prod.snd eq
  have k : u.1.toFinset = par ∩ L := by
    rw [← ep]
    ext i
    simp only [List.mem_toFinset,bitmap_mem hp]
  have e : (u.2.map (choice (par ∩ L))).toFinset =
      (A.map (choice (par ∩ L))).toFinset := by
    ext a
    simp only [List.mem_toFinset,List.mem_map,bitmap_mem ha]
  refine scalarFour_tests g c.m ⟨decodePlan u,?_,k.symm,?_,?_⟩
  · rw [← decode_reference]
    exact List.mem_map.mpr ⟨u,hu,rfl⟩
  · dsimp only [decodePlan]
    rw [k]
    intro a m
    obtain ⟨n,h,rfl⟩ := List.mem_map.mp m
    exact (v _ ((bitmap_mem ha n).mp h)).2
  · dsimp only [decodePlan]
    rw [k,e,ea]
    exact c.losses

end TapeRigidity.JD04.Scan
end
end
