import Conjectures.TriangleLogSaving.Og04.Sparse
import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.Complete
import Conjectures.TriangleLogSaving.Og04.CertifiedPart01
import Conjectures.TriangleLogSaving.Og04.FourPlan

/- Specialization of JD04, Certified (wcwishson). Only the recovery-dependent
   arguments change. The original finite certificates are imported unchanged. -/

section
noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Stripe
open JG11
variable {f : ℕ → ℕ} {L : Block} {H : Family} {i : ℕ}

lemma row_charge_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ)) (hi : i ∈ L) :
    (∑ x ∈ row i, label f x) = label f (gap (owner i)) := by
  have old {j : ℕ} (hj : j ∈ rows) (e : owner j = owner i) (ne : j ≠ i) :
      (∑ x ∈ row j, label f x) = 0 :=
    g.laws _ (g.ret _ hj (fun h => ne (su h hi e)))
  rcases all_rows (g.lost hi) with hp|hk
  · rw [own_par hp,kids_total _ hp]
    have h : ∀ j ∈ below i, (∑ x ∈ row j, label f x) = 0 := by
      intro j hj
      obtain ⟨hj',e⟩ := unchild hj
      exact old (kids_rows hj') (e.trans (own_par hp).symm)
        (fun he => (mem_range.mp hp).not_ge (he ▸ (mem_Ico.mp hj').1))
    rw [sum_eq_zero h,add_zero]
  · have e : owner i ≠ i := fun he =>
      (mem_range.mp (own i)).not_ge (he.symm ▸ (mem_Ico.mp hk).1)
    have z := old (par_rows (own i)) (own_par (own i)) e
    rw [kids_total _ (own i),sum_eq_single_of_mem i (child hk)
      (fun j hj ne => old (kids_rows (unchild hj).1) (unchild hj).2 ne)] at z
    exact binary_flip z

lemma row_select_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (hi : i ∈ L) (j k : ℕ) :
    dig (takeRow (colored f k) i) j =
      (if (code i).testBit j then label f (gap (owner i)) else 0) k := by
  have e := (color_row f k (g.lost hi)).trans (congrFun (row_charge_tests g su hi) k)
  simp only [takeRow,e]
  by_cases h : label f (gap (owner i)) k = 0
  · rw [ite_eq_left h,digit_zero]
    split <;> simp [h]
  rw [ite_eq_right h]
  have t := (by decide : ∀ a : K, a ≠ 0 → a = 1) _ h
  rw [dig]
  split <;> simp [t]

lemma reconstructed_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (j k : ℕ) :
    (∑ i ∈ L, if (code i).testBit j then label f (gap (owner i)) else 0) k =
      dig (pack (colored f k) ^^^ adjust (colored f k)) j := by
  rw [← rewrite_word (color_admissible_tests g k),mix_digit _ _ List.nodup_range,
    List.toFinset_range,Finset.sum_apply]
  calc
    _ = ∑ i ∈ L, dig (takeRow (colored f k) i) j :=
        sum_congr rfl (fun i hi => (row_select_tests g su hi j k).symm)
    _ = ∑ i ∈ rows, dig (takeRow (colored f k) i) j :=
      sum_subset g.lost (fun i hi hn => by
        rw [takeRow,ite_eq_left ((color_admissible_tests g k).2.2 _ hi hn),digit_zero])

lemma syndrome_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ)) (j : ℕ) (_hj : j < 6) :
    (∑ i ∈ L, if (ck2 i).testBit j then label f (gap (owner i)) else 0) = 0 := by
  have h : (∑ i ∈ L, if (ck2 i).testBit j then label f (gap (owner i)) else 0) =
      ∑ i ∈ L, if (code i).testBit (171+j) then label f (gap (owner i)) else 0 := by
    apply sum_congr rfl
    intro i hi
    rw [ck2_checked i (g.lost hi),Nat.testBit_shiftRight]
  rw [h]
  funext k
  rw [reconstructed_tests g su,dig,adjusted_lt (color_admissible_tests g k) (by omega)]
  rfl

lemma spare_reconstruct_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    (j : ℕ) (hj : j < 7) :
    (∑ i ∈ L, if (code i).testBit (spare j) then label f (gap (owner i)) else 0) =
      label f (spare j) := by
  obtain ⟨pt,z,_⟩ := spare_checked j (mem_range.mpr hj)
  funext k
  have dz : dig (adjust (colored f k)) (spare j) = 0 := by
    rw [adjust]
    split <;> simp [dig,z]
  rw [reconstructed_tests g su,digit_xor,dz,add_zero,dig]
  simp only [pack_spec,colored,mem_filter,pt,true_and]
  rfl

lemma zero_reading_tests (g : TestState f L H) (su : Set.InjOn owner (↑L : Set ℕ))
    {j : ℕ} (h : j < 7) : reading f L j = 0 := by
  rcases lt_or_eq_of_le (show j ≤ 6 by omega) with hj | rfl
  · refine Eq.trans ?_ (syndrome_tests g su j hj)
    apply sum_congr rfl
    intro i hi
    rw [(tag14_checked i (g.lost hi)).1 _ (mem_range.mpr hj)]
    rfl
  have e : L.filter (· ∈ par) = par ∩ L := by ext; simp [and_comm]
  have eq : reading f L 6 = ∑ i ∈ L, if i ∈ par then label f (gap i) else 0 := by
    apply sum_congr rfl
    intro i hi
    have ex := (tag14_checked i (g.lost hi)).2.1
    by_cases pi : i ∈ par
    · rw [ite_eq_left (ex.mpr pi),ite_eq_left pi,charge,own_par pi]
    rw [ite_eq_right (mt ex.mp pi),ite_eq_right pi]
  rw [eq,← sum_filter,e,label_gap_total_tests g su]

lemma lit_reading_tests (g : TestState f L H) (c : FourPlan.Core f L)
    {j : ℕ} (h : j < 7) : reading f L (7+j) ≠ 0 := by
  have e : reading f L (7+j) = label f (spare j) := by
    refine Eq.trans ?_ (spare_reconstruct_tests g c.su j h)
    apply sum_congr rfl
    intro i hi
    rw [(tag14_checked i (g.lost hi)).2.2 _ (mem_range.mpr h)]
    rfl
  rw [e]
  exact spare_lit c j h

end TapeRigidity.JD04.Stripe
end
end
section
noncomputable section
open Finset BalancedCuts
namespace TapeRigidity.JD04.Scan
open FourPlan Stripe Matching
variable {f : ℕ → ℕ} {L : Block} {H : Family} {P A B : List ℕ}
  {w k i j n p s : ℕ} {a : Alt}

lemma mismatch_off_tests (g : TestState f L H) (c : Core f L) (r : Reads f k w 0 P)
    (ep : P.toFinset = par ∩ L) (v : Valid L H a)
    (h : ¬ (a.two = false ∧ a.weak.card = 2))
    (hi : i ∈ a.arms) (hm : near i ∈ a.weak)
    (b : (perm s).testBit w = true ↔ label f (gap (owner i)) k ≠ 0) :
    (mismatch P s i).testBit w = false := by
  obtain ⟨j,hj,e,U,t⟩ := v.active h hm
  have ij := arms_inj v hj hi e
  subst j
  have eq := t.labels_tests g c (v.sub hi)
  have m := r.find ep (v.shape.2.2.2.1 hm)
  have u := Bool.eq_iff_iff.mpr (b.trans (by rw [eq];exact m.symm))
  rw [mismatch,Nat.testBit_xor,u]
  simp

lemma base_off_tests (g : TestState f L H) (c : Core f L) (r : Reads f k w 0 P)
    (ep : P.toFinset = par ∩ L) (v : Valid L H (cleanWeak (par ∩ L) i)) :
    (mixedBase P i).testBit w = false := by
  have d := (distinct _ v.shape.1).2
  change base (base i + 28) ≠ base (base i + 56) at d
  obtain ⟨_,U,t⟩ := v.baseSplit rfl (by simp [cleanWeak,baseWeak,d])
  have eq := t.labels_tests g c (mem_filter.mp v.root).1
  change label f (gap (base (base i + 28))) = label f (gap (base (base i + 56))) at eq
  have sub : baseWeak i ⊆ par ∩ L := v.shape.2.2.2.1
  have a := r.find ep (sub (mem_insert_self _ _))
  have b := r.find ep (sub (mem_insert_of_mem (mem_singleton_self _)))
  have e := Bool.eq_iff_iff.mpr (a.trans (by rw [eq];exact b.symm))
  rw [mixedBase,Nat.testBit_xor,e]
  simp

lemma badBits_off_tests (g : TestState f L H) (c : Core f L) (r : Reads f k w 0 P)
    (ep : P.toFinset = par ∩ L) (v : Valid L H (choice (par ∩ L) n))
    (b : Reads f k w s (atoms n)) : (badBits P s n).testBit w = false := by
  unfold choice at v
  unfold atoms at b
  unfold badBits
  dsimp only at v b ⊢
  generalize n / 56 = t at v b ⊢
  generalize n % 56 + 28 = i at v b ⊢
  rcases t with _|(_|(_|(_|(_|(_|t)))))
  · exact Nat.zero_testBit w
  · exact mismatch_off_tests g c r ep v (by simp [twinFree]) (i := i) (Alt.first _)
      (mem_singleton_self _) b.first
  · exact mismatch_off_tests g c r ep v (by simp [twinFree]) (i := mate i)
      (mem_insert_of_mem (mem_singleton_self _)) (mem_singleton_self _) b.second
  · exact mismatch_off_tests g c r ep v (by simp [singleWeak]) (i := i) (Alt.first _)
      (mem_singleton_self _) b.first
  · exact base_off_tests g c r ep v
  · have x := mismatch_off_tests g c r ep v (by simp [twinWeak]) (i := i) (Alt.first _)
      (mem_insert_self _ _) b.first
    have y := mismatch_off_tests g c r ep v (by simp [twinWeak]) (i := mate i)
      (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _)) b.second
    change (mismatch P s i ||| mismatch P (s+1) (mate i)).testBit w = false
    rw [Nat.testBit_or,x,y]
    rfl
  · exact Nat.zero_testBit w

lemma errors_off_tests (g : TestState f L H) (c : Core f L) (r : Reads f k w 0 P)
    (ep : P.toFinset = par ∩ L) (v : ∀ n ∈ A, n < 392 ∧ Valid L H (choice (par ∩ L) n))
    (b : Reads f k w s (A.flatMap atoms)) : (errors P s A).testBit w = false := by
  induction A generalizing s with
  | nil => exact Nat.zero_testBit w
  | cons n A ih =>
    rw [List.flatMap_cons] at b
    rw [errors,Nat.testBit_or,badBits_off_tests g c r ep (v n (by simp)).2 b.append.1,
      ih (fun i h => v i (List.mem_cons_of_mem _ h)) b.append.2]
    rfl

theorem charges_valid_tests (g : TestState f L H) (c : Core f L) (ep : P.toFinset = par ∩ L)
    (np : P.length = 4) (v : ∀ n ∈ A, n < 392 ∧ Valid L H (choice (par ∩ L) n))
    (len : (P ++ A.flatMap atoms).length = 10) (k : ℕ) :
    (charges P A).testBit (assignment f (P ++ A.flatMap atoms) k) = true := by
  let R := P ++ A.flatMap atoms
  let x := assignment f R k
  have hx : x < 1024 := by
    have h := assignment_lt f R k
    change R.length = 10 at len
    rw [len] at h
    exact h
  have r : Reads f k x 0 (P ++ A.flatMap atoms) := by
    intro j hj
    rw [zero_add,perm_spec hx (by omega)]
    exact assignment_spec f R k j hj
  have t := r.append.2
  rw [zero_add,np] at t
  rw [charges,Nat.testBit_xor,errors_off_tests g c r.append.1 ep v t,one,
    Nat.testBit_two_pow_sub_one,decide_eq_true hx]
  rfl

end TapeRigidity.JD04.Scan
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04.Scan
open FourPlan Wide Matching
variable {f : ℕ → ℕ} {L K : Block} {H : Family} {i j k n : ℕ}

theorem limits_exclude_tests (g : TestState f L H) (c : Core f L) (l : Lane L k)
    (m : Miss L H i) (_a : n < 392) (v : Valid L H (choice (par ∩ L) n))
    (t : LocalCost L H) : ¬ (limits k i).testBit n = true := by
  rw [limits,joinAt]
  rintro ⟨d,hd,w⟩
  have h := List.mem_range.mp hd
  have pj : d+28 ∈ pairs := mem_Ico.mpr (by omega)
  split at w
  next e =>
    obtain ⟨b,U,x⟩ := code_active v pj w
    exact block_impossible_tests g c l m b x t e
  · simp at w

end TapeRigidity.JD04.Scan
end
end
section
noncomputable section
open Finset BalancedCuts PhaseRows
namespace TapeRigidity.JD04.Scan
open FourPlan Wide Matching
variable {f : ℕ → ℕ} {L : Block} {H : Family} {i j k n p h t : ℕ}
  {P : List ℕ} {W : ℕ → ℕ}

theorem comp_exclude_tests (g : TestState f L H) (c : Core f L) (l : Lane L k)
    (m : Miss L H i) (a : n < 392) (v : Valid L H (choice (par ∩ L) n))
    (t : LocalCost L H) (ep : P = column k) (hw : ∀ h < 8, W h = blockWord i h) :
    ¬ (compressed P k i W).testBit n = true :=
  fun e => limits_exclude_tests g c l m a v t (compressed_sub l ep hw e)

end TapeRigidity.JD04.Scan
end
end
