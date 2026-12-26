import Conjectures.TriangleLogSaving.Pb06.SafetyBase

/- Adapted from the-little-bee's Apache-2.0 Ow01 proof, commit 5d8301ba4,
lean/Conjectures/TriangleLogSaving/Ow01.lean and Ow01/{Frame,Triangles,Minors}.lean
in https://github.com/CGandGameEngineLearner/goldbach-proofs.
Changes for Pb06: a common 171-row inverse and a parametric certificate for
183 rows, with new graph, relation and minor checks for each of four families. -/

namespace PBGuard
open Finset

def ouGN (g i : ℕ) : ℕ := (g >>> (183*i)) % 2^183

def ouWalk (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, s => s == 0
  | n+1, s => if s == 0 then true else
      f s.log2 && ouWalk f n (s % 2^s.log2)

def allTriples (g : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  (List.range 183).all fun k =>
    ouWalk (fun j =>
      ouWalk (fun i => f i j k) 183 ((ouGN g j &&& ouGN g k) % 2^j))
      183 (ouGN g k % 2^k)

def ouBig (t i j : ℕ) : ℕ :=
  if (ouRM t i &&& ouRM t j) == 0 then
    (((2^171-1) ^^^ ouRM t i) % 2^171)
  else ouRM t i

def ouPairCheck (t g i j : ℕ) : Bool :=
  ((ouGN g i).testBit j == (ouGN g j).testBit i) &&
  (if (ouGN g i).testBit j then (ouGN g i &&& ouGN g j) != 0
   else ((ouBig t i j &&& ouRM t j) == ouRM t j && ouBig t i j != ouRM t j) ||
     ((ouRM t j &&& ouRM t i) == ouRM t i && ouRM t j != ouRM t i))

def ouGraphCheck (t g : ℕ) : Bool :=
  (List.range 183).all fun j =>
    (ouGN g j != 0 && !(ouGN g j).testBit j) &&
    (List.range j).all fun i => ouPairCheck t g i j

def ouNoFour (g : ℕ) : Bool :=
  allTriples g (fun a b c => (ouGN g a &&& ouGN g b &&& ouGN g c) == 0)

def ouIndex (u s : ℕ) : ℕ := (u >>> (8*(s % 1887))) % 256

def ouIndexOK (t u : ℕ) : Bool :=
  (List.range 183).all fun i => ouIndex u (ouRM t i) == i

private def ouEdge (g i j : ℕ) : Prop := (ouGN g i).testBit j = true

section
variable {t g u : ℕ}

private theorem ouWalk_sound (f : ℕ → Bool) (l s : ℕ) (h : ouWalk f l s = true)
    (x : ℕ) (hx : s.testBit x = true) : f x = true := by
  induction l generalizing s with
  | zero =>
    have he : s = 0 := by simpa only [ouWalk,beq_iff_eq] using h
    simp [he] at hx
  | succ l ih =>
    have hn : s ≠ 0 := by intro he; simp [he] at hx
    rw [ouWalk, ite_eq_right (by simpa using hn), Bool.and_eq_true] at h
    rcases lt_trichotomy x s.log2 with hlt|he|hgt
    · apply ih _ h.2
      simp [Nat.testBit_mod_two_pow,hlt,hx]
    · exact he.symm ▸ h.1
    · have hz := Nat.testBit_lt_two_pow ((Nat.log2_lt hn).mp hgt)
      rw [hz] at hx
      contradiction

private theorem ouGraphAt (hG : ouGraphCheck t g = true) (j : ℕ) (hj : j < 183) :
    (ouGN g j ≠ 0 ∧ (ouGN g j).testBit j = false) ∧
      ∀ i < j, ouPairCheck t g i j = true := by
  have ht := List.all_eq_true.mp hG j (List.mem_range.mpr hj)
  simpa only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',List.all_eq_true,
    List.mem_range] using ht

private theorem ouEdges (hG : ouGraphCheck t g = true) (i j : ℕ) (hij : i < j) (hj : j < 183) :
    (ouGN g i).testBit j = (ouGN g j).testBit i ∧
    (if (ouGN g i).testBit j then (ouGN g i &&& ouGN g j) ≠ 0
     else ((ouBig t i j &&& ouRM t j) = ouRM t j ∧ ouBig t i j ≠ ouRM t j) ∨
       ((ouRM t j &&& ouRM t i) = ouRM t i ∧ ouRM t j ≠ ouRM t i)) := by
  have ht := (ouGraphAt hG j hj).2 i hij
  unfold ouPairCheck at ht
  rw [Bool.and_eq_true,beq_iff_eq] at ht
  by_cases h : (ouGN g i).testBit j = true <;> simpa [h] using ht

private theorem ouFlip (hG : ouGraphCheck t g = true) {i j : ℕ} (hi : i < 183) (hj : j < 183)
    (he : ouEdge g i j) : ouEdge g j i := by
  unfold ouEdge at *
  rcases lt_trichotomy i j with h|rfl|h
  · rw [← (ouEdges hG i j h hj).1]
    exact he
  · exact he
  · rw [(ouEdges hG j i h hi).1]
    exact he

private theorem ouDifferent (hG : ouGraphCheck t g = true) {i j : ℕ} (hi : i < 183) (he : ouEdge g i j) : i ≠ j := by
  intro hij
  subst j
  unfold ouEdge at he
  rw [(ouGraphAt hG i hi).1.2] at he
  contradiction

private theorem ouNext (hG : ouGraphCheck t g = true) (i : ℕ) (hi : i < 183) : ∃ j < 183, ouEdge g i j := by
  have hn := (ouGraphAt hG i hi).1.1
  exact ⟨(ouGN g i).log2, (Nat.log2_lt hn).mpr (Nat.mod_lt _ (Nat.pow_pos (by decide))),
    Nat.testBit_log2 hn⟩

private theorem ouCommon (hG : ouGraphCheck t g = true) {i j : ℕ} (hi : i < 183) (hj : j < 183)
    (he : ouEdge g i j) : ∃ k < 183, ouEdge g i k ∧ ouEdge g j k := by
  have hn : (ouGN g i &&& ouGN g j) ≠ 0 := by
    rcases lt_or_gt_of_ne (ouDifferent hG hi he) with h|h
    · unfold ouEdge at he
      simpa only [ite_eq_left he] using (ouEdges hG i j h hj).2
    · rw [Nat.and_comm]
      have he' := ouFlip hG hi hj he
      unfold ouEdge at he'
      simpa only [ite_eq_left he'] using (ouEdges hG j i h hi).2
  have ht := Nat.testBit_log2 hn
  rw [Nat.testBit_and,Bool.and_eq_true] at ht
  exact ⟨_, (Nat.log2_lt hn).mpr (Nat.and_lt_two_pow _
    (show ouGN g j < 2^183 from Nat.mod_lt _ (Nat.pow_pos (by decide)))),ht⟩

private theorem ouTriples_sound (hG : ouGraphCheck t g = true) (f : ℕ → ℕ → ℕ → Bool) (hf : allTriples g f = true)
    (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < 183)
    (he : ouEdge g i j) (he' : ouEdge g i k) (he'' : ouEdge g j k) : f i j k = true := by
  have hy := List.all_eq_true.mp hf k (List.mem_range.mpr hk)
  have h1 := ouFlip hG (hij.trans (hjk.trans hk)) (hjk.trans hk) he
  have h2 := ouFlip hG (hij.trans (hjk.trans hk)) hk he'
  have h3 := ouFlip hG (hjk.trans hk) hk he''
  unfold ouEdge at h1 h2 h3
  have ht := ouWalk_sound _ _ _ hy j (by simp [hjk,h3])
  exact ouWalk_sound _ _ _ ht i (by simp [hij,h1,h2])

private def ouCut (s : ℕ) : Finset ℕ := (range 171).filter fun x => s.testBit x

private theorem ouRMlt (t i : ℕ) : ouRM t i < 2^171 := Nat.mod_lt _ (Nat.pow_pos (by decide))

private theorem ouBigLin (i j : ℕ) (m : ℕ → ℝ) (hi : ouLin ((ouRow t) i) m = 0) :
    ouLin (ouCut (ouBig t i j)) m = 0 := by
  unfold ouBig
  split
  · refine Eq.trans (b := -ouLin ((ouRow t) i) m) ?_ (by rw [hi,neg_zero])
    unfold ouLin
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro x hx
    have h := mem_range.mp hx
    simp only [ouCut,ouRow,mem_filter,hx,true_and,Nat.testBit_mod_two_pow,
      Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true h]
    cases (ouRM t i).testBit x <;> simp
  · exact hi

set_option maxRecDepth 4096 in
private theorem ouStrict (A B : ℕ) (ha : A < 2^171) (hb : B < 2^171)
    (hs : A &&& B = B) (hn : A ≠ B)
    (m : ℕ → ℝ) (hm : ∀ x ∈ range 171, 0 < m x) :
    ouLin (ouCut A) m < ouLin (ouCut B) m := by
  have sub : ∀ x, B.testBit x = true → A.testBit x = true := by
    intro x hx
    have ht := congrArg (fun t : ℕ => t.testBit x) hs
    change (A &&& B).testBit x = B.testBit x at ht
    simpa only [Nat.testBit_and,hx,Bool.and_true] using ht
  have witness : ∃ x ∈ range 171, A.testBit x = true ∧ B.testBit x = false := by
    by_contra hh
    apply hn
    apply Nat.eq_of_testBit_eq
    intro x
    by_cases he : x < 171
    · cases hb' : B.testBit x with
      | true => exact sub x hb'
      | false =>
        cases ha' : A.testBit x with
        | true => exact False.elim (hh ⟨x,mem_range.mpr he,ha',hb'⟩)
        | false => rfl
    · have hv : (2:ℕ)^171 ≤ 2^x := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (ha.trans_le hv), Nat.testBit_lt_two_pow (hb.trans_le hv)]
  obtain ⟨x,hx,ha',hb'⟩ := witness
  unfold ouLin
  apply sum_lt_sum
  · intro y hy
    simp only [ouCut,mem_filter,hy,true_and]
    by_cases hby : B.testBit y = true
    · rw [ite_eq_left hby, ite_eq_left (sub _ hby)]
    · rw [ite_eq_right hby]
      split
      · exact le_trans (neg_nonpos.mpr (hm y hy).le) (hm y hy).le
      · exact le_rfl
  · refine ⟨x,hx,?_⟩
    simp only [ouCut,mem_filter,hx,true_and,ha',hb',Bool.false_eq_true,ite_true,ite_false]
    exact lt_trans (neg_lt_zero.mpr (hm x hx)) (hm x hx)

set_option maxRecDepth 4096 in
private theorem ouBalEdge (hG : ouGraphCheck t g = true) (m : ℕ → ℝ) (hm : ∀ x ∈ range 171, 0 < m x)
    {i j : ℕ} (hij : i < j) (hj : j < 183)
    (hi' : ouLin ((ouRow t) i) m = 0) (hj' : ouLin ((ouRow t) j) m = 0) :
    ouEdge g i j := by
  by_contra he
  unfold ouEdge at he
  have hu := (ouEdges hG i j hij hj).2
  rw [ite_eq_right he] at hu
  have ha : ouBig t i j < 2^171 := by
    unfold ouBig
    split
    · exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    · exact ouRMlt t i
  rcases hu with hu|hu
  · have hlt := ouStrict _ _ ha (ouRMlt t j) hu.1 hu.2 m hm
    rw [ouBigLin i j m hi'] at hlt
    exact (ne_of_gt hlt) hj'
  · have hlt := ouStrict _ _ (ouRMlt t j) (ouRMlt t i) hu.1 hu.2 m hm
    change ouLin ((ouRow t) j) m < ouLin ((ouRow t) i) m at hlt
    rw [hj',hi'] at hlt
    exact lt_irrefl _ hlt

private theorem ouGrow (hG : ouGraphCheck t g = true) (A : ℕ → Prop)
    (adj : ∀ i j : ℕ, i < 183 → j < 183 → i ≠ j → A i → A j → ouEdge g i j) :
    ∃ a b c : ℕ, a < 183 ∧ b < 183 ∧ c < 183 ∧
      ouEdge g a b ∧ ouEdge g a c ∧ ouEdge g b c ∧
      ∀ i < 183, A i → i ≠ a → i ≠ b → i ≠ c →
        ouEdge g a i ∧ ouEdge g b i ∧ ouEdge g c i := by
  have first : ∃ a < 183, ∀ i < 183, A i → A a := by
    by_cases hh : ∃ a < 183, A a
    · obtain ⟨a,ha,ha'⟩ := hh
      exact ⟨a,ha,fun _ _ _ => ha'⟩
    exact ⟨0,by decide,fun i hi ai => False.elim (hh ⟨i,hi,ai⟩)⟩
  obtain ⟨a,ha,pa⟩ := first
  have second : ∃ b < 183, ouEdge g a b ∧ ∀ i < 183, A i → i ≠ a → A b := by
    by_cases hh : ∃ b < 183, A b ∧ b ≠ a
    · obtain ⟨b,hb,hb',hne⟩ := hh
      exact ⟨b,hb,adj a b ha hb hne.symm (pa b hb hb') hb',fun _ _ _ _ => hb'⟩
    obtain ⟨b,hb,he⟩ := ouNext hG a ha
    exact ⟨b,hb,he,fun i hi ai hia => False.elim (hh ⟨i,hi,ai,hia⟩)⟩
  obtain ⟨b,hb,ab,pb⟩ := second
  have third : ∃ c < 183, ouEdge g a c ∧ ouEdge g b c ∧
      ∀ i < 183, A i → i ≠ a → i ≠ b → A c := by
    by_cases hh : ∃ c < 183, A c ∧ c ≠ a ∧ c ≠ b
    · obtain ⟨c,hc,hc',hca,hcb⟩ := hh
      exact ⟨c,hc,adj a c ha hc hca.symm (pa c hc hc') hc',
        adj b c hb hc hcb.symm (pb c hc hc' hca) hc',fun _ _ _ _ _ => hc'⟩
    obtain ⟨c,hc,ac,bc⟩ := ouCommon hG ha hb ab
    exact ⟨c,hc,ac,bc,fun i hi ai hia hib => False.elim (hh ⟨i,hi,ai,hia,hib⟩)⟩
  obtain ⟨c,hc,ac,bc,pc⟩ := third
  exact ⟨a,b,c,ha,hb,hc,ab,ac,bc,fun i hi ai hia hib hic =>
    ⟨adj a i ha hi hia.symm (pa i hi ai) ai,
     adj b i hb hi hib.symm (pb i hi ai hia) ai,
     adj c i hc hi hic.symm (pc i hi ai hia hib) ai⟩⟩

private theorem ouSorted (hG : ouGraphCheck t g = true) (a b c : ℕ) (ha : a < 183) (hb : b < 183) (hc : c < 183)
    (ab : ouEdge g a b) (ac : ouEdge g a c) (bc : ouEdge g b c) :
    ∃ i j k : ℕ, i < j ∧ j < k ∧ k < 183 ∧
      ouEdge g i j ∧ ouEdge g i k ∧ ouEdge g j k ∧
      (∀ x : ℕ, (x = i ∨ x = j ∨ x = k) ↔ (x = a ∨ x = b ∨ x = c)) ∧
      ∀ x : ℕ, ouEdge g a x → ouEdge g b x → ouEdge g c x →
        ouEdge g i x ∧ ouEdge g j x ∧ ouEdge g k x := by
  have ba := ouFlip hG ha hb ab
  have ca := ouFlip hG ha hc ac
  have cb := ouFlip hG hb hc bc
  rcases lt_or_gt_of_ne (ouDifferent hG ha ab) with hab|hba
  · rcases lt_or_gt_of_ne (ouDifferent hG hb bc) with hbc|hcb
    · exact ⟨a,b,c,hab,hbc,hc,ab,ac,bc,fun _ => Iff.rfl,fun _ x y z => ⟨x,y,z⟩⟩
    rcases lt_or_gt_of_ne (ouDifferent hG ha ac) with hac|hca
    · exact ⟨a,c,b,hac,hcb,hb,ac,ab,cb,by intro; omega,fun _ x y z => ⟨x,z,y⟩⟩
    · exact ⟨c,a,b,hca,hab,hb,ca,cb,ab,by intro; omega,fun _ x y z => ⟨z,x,y⟩⟩
  · rcases lt_or_gt_of_ne (ouDifferent hG ha ac) with hac|hca
    · exact ⟨b,a,c,hba,hac,hc,ba,bc,ac,by intro; omega,fun _ x y z => ⟨y,x,z⟩⟩
    rcases lt_or_gt_of_ne (ouDifferent hG hb bc) with hbc|hcb
    · exact ⟨b,c,a,hbc,hca,ha,bc,ba,ca,by intro; omega,fun _ x y z => ⟨y,z,x⟩⟩
    · exact ⟨c,b,a,hcb,hba,ha,cb,ca,ba,by intro; omega,fun _ x y z => ⟨z,y,x⟩⟩

theorem ouCover (hG : ouGraphCheck t g = true) (hN : ouNoFour g = true) (f : ℕ → ℕ → ℕ → Bool) (hf : allTriples g f = true)
    (m : ℕ → ℝ) (hm : ∀ x ∈ range 171, 0 < m x) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ c < 183 ∧ f a b c = true ∧
      ∀ i < 183, ouLin ((ouRow t) i) m = 0 → i = a ∨ i = b ∨ i = c := by
  let A := fun i => ouLin ((ouRow t) i) m = 0
  have adj : ∀ i j : ℕ, i < 183 → j < 183 → i ≠ j → A i → A j → ouEdge g i j := by
    intro i j hi hj hne ai aj
    rcases lt_or_gt_of_ne hne with h|h
    · exact ouBalEdge hG m hm h hj ai aj
    · exact ouFlip hG hj hi (ouBalEdge hG m hm h hi aj ai)
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc,hgrow⟩ := ouGrow hG A adj
  obtain ⟨i,j,k,hij,hjk,hk,ij,ik,jk,heq,hs⟩ := ouSorted hG a b c ha hb hc ab ac bc
  refine ⟨i,j,k,hij,hjk,hk,ouTriples_sound hG f hf i j k hij hjk hk ij ik jk,?_⟩
  intro x hx hx'
  rw [heq x]
  by_contra hn
  obtain ⟨ax,bx,cx⟩ := hgrow x hx hx' (fun h => hn (.inl h))
    (fun h => hn (.inr (.inl h))) (fun h => hn (.inr (.inr h)))
  obtain ⟨ix,jx,kx⟩ := hs x ax bx cx
  have h0 : (ouGN g i &&& ouGN g j &&& ouGN g k) = 0 :=
    eq_of_beq (ouTriples_sound hG _ hN i j k hij hjk hk ij ik jk)
  have ht : (ouGN g i &&& ouGN g j &&& ouGN g k).testBit x = true := by
    unfold ouEdge at ix jx kx
    simp [ix,jx,kx]
  simp [h0] at ht

theorem ouFree (hG : ouGraphCheck t g = true) (hN : ouNoFour g = true) :
    ∀ F ∈ ((range 183).image (ouRow t)).powersetCard 4, ¬ ∃ m : ℕ → ℝ,
      (∀ x ∈ range 171, 0 < m x) ∧ ∀ C ∈ F, ouLin C m = 0 := by
  intro F hf
  rintro ⟨m,hm,hb⟩
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hf
  obtain ⟨a,b,c,_,_,_,_,hc⟩ := ouCover hG hN _ hN m hm
  have ha : F ⊆ {(ouRow t) a, (ouRow t) b, (ouRow t) c} := by
    intro C hC
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hsub hC)
    simp only [mem_insert, mem_singleton]
    rcases hc i (mem_range.mp hi) (hb _ hC) with h|h|h
    · exact .inl (congrArg (ouRow t) h)
    · exact .inr (.inl (congrArg (ouRow t) h))
    · exact .inr (.inr (congrArg (ouRow t) h))
  have h₁ := card_le_card ha
  have h₂ := card_insert_le ((ouRow t) a) {(ouRow t) b, (ouRow t) c}
  have h₃ := card_insert_le ((ouRow t) b) {(ouRow t) c}
  rw [card_singleton] at h₃
  omega

private theorem ouIndexEq (hI : ouIndexOK t u = true) (i : ℕ) (hi : i < 183) : (ouIndex u) (ouRM t i) = i :=
  eq_of_beq (List.all_eq_true.mp hI i (List.mem_range.mpr hi))

theorem ouInj (hI : ouIndexOK t u = true) (i j : ℕ) (hi : i < 183) (hj : j < 183) (he : (ouRow t) i = (ouRow t) j) :
    i = j := by
  have he' : ouRM t i = ouRM t j := by
    apply Nat.eq_of_testBit_eq
    intro x
    by_cases hx : x < 171
    · have h : x ∈ (ouRow t) i ↔ x ∈ (ouRow t) j := by rw [he]
      simp only [ouRow,mem_filter,mem_range,hx,true_and] at h
      exact Bool.eq_iff_iff.mpr h
    · have hv : (2:ℕ)^171 ≤ 2^x := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow ((ouRMlt t i).trans_le hv),
        Nat.testBit_lt_two_pow ((ouRMlt t j).trans_le hv)]
  exact (ouIndexEq hI i hi).symm.trans ((congrArg (ouIndex u) he').trans (ouIndexEq hI j hj))

end

end PBGuard
