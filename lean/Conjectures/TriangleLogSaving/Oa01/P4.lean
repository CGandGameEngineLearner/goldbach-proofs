import Conjectures.TriangleLogSaving.Oa01.P1
import Conjectures.TriangleLogSaving.Oa01.P2
import Conjectures.TriangleLogSaving.Oa01.P3

open Finset

namespace WOa01

lemma sep_symm (U : Finset ℕ) (x y : ℕ) : sep U x y ↔ sep U y x := by unfold sep; tauto

lemma fix_two_of_not_exc {x y z w : ℕ} (xy : x < y)
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (ne1 : ¬(x = z ∧ y = w)) (ne2 : ¬(y = z ∧ x = w))
    (hnot1 : (z, w) ∉ excList x y) (hnot2 : (w, z) ∉ excList x y)
    (c : Finset ℕ × Finset ℕ × Finset ℕ) :
    2 ≤ (I.filter fun i => sep (tab c i) x y ∧ ¬ sep (tab c i) z w).card := by
  have hc := List.all_eq_true.mp (passFix x hx) y (List.mem_range.mpr (mem_range.mp hy))
  have he : (cover (actFix x y)).2 = excMask x y := by simpa [checkFix, not_le.mpr xy] using hc
  have hp : pos z w < 29241 := by
    unfold pos; have := mem_range.mp hz; have := mem_range.mp hw; omega
  have hbit : (cover (actFix x y)).2.testBit (pos z w) ≠ true := by
    rw [he]; exact excMask_false hx hy hz hw ne1 ne2 hnot1 hnot2 (excList_sub_D hx)
  obtain ⟨i, hi, j, hj, hne, gi, gj⟩ := two_hits _ _ hbit hp (actFix_nodup hx hy)
  have aux (k : ℕ) (hk : k ∈ actFix x y) (gk : (flags k).testBit (pos z w) ≠ true) :
      k ∈ I.filter fun m => sep (tab c m) x y ∧ ¬ sep (tab c m) z w := by
    obtain ⟨hkf, hsep⟩ := actFix_mem hx hy hk
    have hkI : k ∈ I := (mem_sdiff.mp hkf).1
    rw [mem_filter, tab_fix c hkf]
    exact ⟨hkI, hsep, fun hs => gk ((flags_spec hz hw (row0_sub k hkI)).mpr hs)⟩
  exact one_lt_card.mpr ⟨i, aux i hi gi, j, aux j hj gj, hne⟩

/-! ### Additive decomposition for weak triples, weak quads, and necessity witnesses -/

def condFix (x y z w : ℕ) : ℕ :=
  (actFix x y).countP (fun i => !sepL (row0 i) z w)

def condPairL (H U : List ℕ) (x y z w : ℕ) : ℕ :=
  (if sepL U x y && !sepL U z w then 1 else 0) +
  (if sepL (H.filter (fun a => !U.contains a)) x y && !sepL (H.filter (fun a => !U.contains a)) z w then 1 else 0)

def minPair (H : List ℕ) (L : List (List ℕ)) (x y z w : ℕ) : ℕ :=
  if H.contains x || H.contains y then
    L.foldl (fun m U => min m (condPairL H U x y z w)) 2
  else 0

def maxPair (H : List ℕ) (L : List (List ℕ)) (p : List ℕ → Bool) (x y z w : ℕ) : ℕ :=
  if H.contains x || H.contains y then
    L.foldl (fun m U => if p U then max m (condPairL H U x y z w) else m) 0
  else 0

lemma sepL_iff (L : List ℕ) (x y : ℕ) : sepL L x y = true ↔ sep L.toFinset x y := by
  unfold sepL sep
  simp only [bne_iff_ne, ne_eq, List.mem_toFinset]
  by_cases hx : x ∈ L <;> by_cases hy : y ∈ L <;> simp [hx, hy]

lemma foldl_min_le (L : List (List ℕ)) (f : List ℕ → ℕ) (init : ℕ) :
    ∀ U ∈ L, L.foldl (fun m V => min m (f V)) init ≤ f U := by
  induction L generalizing init with
  | nil => intro U h; cases h
  | cons a rest ih =>
    intro U hU; simp only [List.foldl_cons]
    rcases List.mem_cons.mp hU with rfl | hrest
    · have hle : ∀ (l : List (List ℕ)) (m : ℕ), l.foldl (fun acc V => min acc (f V)) m ≤ m := by
        intro l; induction l with
        | nil => intro m; exact le_rfl
        | cons b bs ihb => intro m; exact (ihb _).trans (min_le_left _ _)
      exact (hle rest _).trans (min_le_right _ _)
    · exact ih (min init (f a)) U hrest

lemma le_foldl_max (L : List (List ℕ)) (f : List ℕ → ℕ) (p : List ℕ → Bool) (init : ℕ) :
    ∀ U ∈ L, p U = true → f U ≤ L.foldl (fun m V => if p V then max m (f V) else m) init := by
  induction L generalizing init with
  | nil => intro U h; cases h
  | cons a rest ih =>
    intro U hU hpU; simp only [List.foldl_cons]
    rcases List.mem_cons.mp hU with rfl | hrest
    · rw [if_pos hpU]
      have hge : ∀ (l : List (List ℕ)) (m : ℕ),
          m ≤ l.foldl (fun acc V => if p V then max acc (f V) else acc) m := by
        intro l; induction l with
        | nil => intro m; exact le_rfl
        | cons b bs ihb =>
          intro m; simp only [List.foldl_cons]
          split
          · exact (le_max_left _ _).trans (ihb _)
          · exact ihb _
      exact (le_max_right _ _).trans (hge rest _)
    · exact ih _ U hrest hpU

lemma minPair_le (H : List ℕ) (L : List (List ℕ)) (x y z w : ℕ) {U : List ℕ} (hU : U ∈ L) :
    minPair H L x y z w ≤ condPairL H U x y z w := by
  unfold minPair; split
  · exact foldl_min_le L (fun V => condPairL H V x y z w) 2 U hU
  · exact Nat.zero_le _

lemma sepL_false_of_not_mem (L : List ℕ) {x y : ℕ} (hx : x ∉ L) (hy : y ∉ L) :
    sepL L x y = false := by
  unfold sepL
  have h1 : L.contains x = false := Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hx)
  have h2 : L.contains y = false := Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hy)
  rw [h1, h2]; rfl

lemma condPairL_zero_of_not_mem (H U : List ℕ) (hsub : ∀ a ∈ U, a ∈ H)
    {x y z w : ℕ} (hx : x ∉ H) (hy : y ∉ H) : condPairL H U x y z w = 0 := by
  have h1 := sepL_false_of_not_mem U (fun h => hx (hsub x h)) (fun h => hy (hsub y h))
  have h2 := sepL_false_of_not_mem (H.filter (fun a => !U.contains a))
    (fun h => hx (List.mem_filter.mp h).1) (fun h => hy (List.mem_filter.mp h).1)
  rw [condPairL, h1, h2]; rfl

lemma le_maxPair (H : List ℕ) (L : List (List ℕ)) (p : List ℕ → Bool) (x y z w : ℕ)
    {U : List ℕ} (hU : U ∈ L) (hpU : p U = true) (hsub : ∀ a ∈ U, a ∈ H) :
    condPairL H U x y z w ≤ maxPair H L p x y z w := by
  unfold maxPair; split
  · exact le_foldl_max L (fun V => condPairL H V x y z w) p 0 U hU hpU
  · rename_i hne
    simp only [Bool.or_eq_true, List.contains_iff_mem, not_or] at hne
    rw [condPairL_zero_of_not_mem H U hsub hne.1 hne.2]

lemma condPairL_eq_card (H U : List ℕ) (i j : ℕ) (hij : i ≠ j)
    (f : ℕ → Finset ℕ) (hi : f i = U.toFinset) (hj : f j = H.toFinset \ U.toFinset)
    (x y z w : ℕ) :
    condPairL H U x y z w =
      (({i, j} : Finset ℕ).filter fun k => sep (f k) x y ∧ ¬ sep (f k) z w).card := by
  rw [filter_insert, filter_singleton]
  have hnot : i ∉ ({j} : Finset ℕ).filter (fun k => sep (f k) x y ∧ ¬ sep (f k) z w) := by
    simp [hij]
  unfold condPairL
  have h1 : (sepL U x y && !sepL U z w) = true ↔ (sep (f i) x y ∧ ¬ sep (f i) z w) := by
    rw [hi, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, sepL_iff, sepL_iff]
  have h2 : (sepL (H.filter (fun a => !U.contains a)) x y &&
      !sepL (H.filter (fun a => !U.contains a)) z w) = true ↔
      (sep (f j) x y ∧ ¬ sep (f j) z w) := by
    rw [hj, ← list_filter_toFinset_sdiff, Bool.and_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, sepL_iff, sepL_iff]
  by_cases c1 : sep (f i) x y ∧ ¬ sep (f i) z w <;>
    by_cases c2 : sep (f j) x y ∧ ¬ sep (f j) z w
  · rw [if_pos c1, if_pos c2, card_pair hij, if_pos (h1.mpr c1), if_pos (h2.mpr c2)]
  · rw [if_pos c1, if_neg c2, if_pos (h1.mpr c1), if_neg (mt h2.mp c2)]; simp
  · rw [if_neg c1, if_pos c2, card_singleton, if_neg (mt h1.mp c1), if_pos (h2.mpr c2)]
  · rw [if_neg c1, if_neg c2, card_empty, if_neg (mt h1.mp c1), if_neg (mt h2.mp c2)]

lemma condFix_eq_card {x y z w : ℕ} (hx : x ∈ D) (hy : y ∈ D)
    (c : Finset ℕ × Finset ℕ × Finset ℕ) :
    condFix x y z w =
      (Ifix.filter fun k => sep (tab c k) x y ∧ ¬ sep (tab c k) z w).card := by
  unfold condFix; rw [List.countP_eq_length_filter]
  have hnod : ((actFix x y).filter (fun i => !sepL (row0 i) z w)).Nodup :=
    (actFix_nodup hx hy).filter _
  rw [← List.toFinset_card_of_nodup hnod]
  refine congrArg Finset.card ?_
  ext k
  simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true,
    sepL_iff, mem_filter]
  constructor
  · rintro ⟨hk, hns⟩; obtain ⟨hkf, hsep⟩ := actFix_mem hx hy hk
    rw [tab_fix c hkf]; exact ⟨hkf, hsep, hns⟩
  · rintro ⟨hkf, hsep, hns⟩; rw [tab_fix c hkf] at hsep hns; refine ⟨?_, hns⟩
    have hmem {a : ℕ} (ha : a ∈ D) : k ∈ colFix a ↔ k ∈ Ifix ∧ a ∈ r0 k := by
      rw [← List.mem_toFinset, ← indexFix_ok a ha, mem_filter]
    simp only [actFix, List.mem_append, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true,
      List.contains_iff_mem, hmem hx, hmem hy]
    unfold sep at hsep; tauto

end WOa01
