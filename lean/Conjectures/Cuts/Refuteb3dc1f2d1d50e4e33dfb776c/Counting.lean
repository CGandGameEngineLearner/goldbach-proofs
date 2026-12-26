import Conjectures.Cuts.Refuteb3dc1f2d1d50e4e33dfb776c.Frame
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.NormNum

open Finset

def osSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => osSum f n + f n

def osCol (j : ℕ) : ℕ := if j = 0 then 169 else if j = 1 then 170 else if j = 2 then 37 else if j = 3 then 117 else 167

def osDualCheck : Bool :=
  (List.range 5).all (fun j => osSum (osV j) 171 == 0) &&
  (List.range 171).all fun i =>
    (osWeight i == -2 * osFold5 (fun j => osV j i)) &&
    (List.range 5).all fun j => decide ((osV j i).natAbs ≤ 33554432)

def osOldCheck : Bool :=
  (List.range 171).all fun i =>
    decide (otOld i ≤ otU) &&
    (osSparse 171 (otOld i) == osFold5 (fun j => if i = osCol j then -13183760 else 0))

set_option maxRecDepth 120000 in
set_option maxHeartbeats 5000000 in
theorem osDualTest : osDualCheck = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 5000000 in
theorem osOldTest : osOldCheck = true := by decide +kernel

private theorem osSparse_sum (n a : ℕ) (hn : n ≤ 171) (ha : a < 2^n) :
    osSparse n a = ∑ i ∈ range 171, if a.testBit i then osWeight i else 0 := by
  induction n generalizing a with
  | zero =>
    have ha0 : a = 0 := by simpa using ha
    simp [ha0,osSparse]
  | succ n ih =>
    by_cases ha0 : a = 0
    · simp [ha0,osSparse]
    let k := a.log2
    let b := a - 2^k
    have hk : k < n+1 := (Nat.log2_lt ha0).mpr ha
    have hle : 2^k ≤ a := Nat.log2_self_le ha0
    have hlt : a < 2^(k+1) := Nat.lt_log2_self
    have hbl : b < 2^k := by
      rw [Nat.two_pow_succ] at hlt
      dsimp only [b]
      omega
    have hb : b < 2^n := lt_of_lt_of_le hbl (Nat.pow_le_pow_right (by decide) (by omega))
    have hkm : k ∈ range 171 := mem_range.mpr (by omega)
    have heq : osWeight k = ∑ i ∈ range 171, if i = k then osWeight i else 0 := by
      simp [hkm]
    rw [osSparse, ite_eq_right ha0]
    simp only [Nat.shiftLeft_eq, one_mul]
    change osWeight k + osSparse n b = _
    rw [heq, ih b (by omega) hb, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy i k with h|h|h
    · have ha' : a.testBit i = b.testBit i := by
        have ht := Nat.testBit_two_pow_add_gt h b
        rwa [show 2^k + b = a from Nat.add_sub_of_le hle] at ht
      rw [ha', ite_eq_right (ne_of_lt h), zero_add]
    · subst i
      rw [ite_eq_left rfl, Nat.testBit_lt_two_pow hbl, Nat.testBit_log2 ha0]
      simp
    · have ha' : a < 2^i := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) h)
      have hb' : b < 2^i := lt_of_lt_of_le hbl (Nat.pow_le_pow_right (by decide) h.le)
      simp [Nat.testBit_lt_two_pow ha', Nat.testBit_lt_two_pow hb', ne_of_gt h]

private theorem osSum_spec (f : ℕ → ℤ) (n : ℕ) :
    osSum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [osSum]
  | succ n ih => rw [osSum, ih, sum_range_succ]

private theorem osDualFacts :
    (∀ j < 5, ∑ i ∈ range 171, osV j i = 0) ∧
    (∀ i < 171, osWeight i = -2 * osFold5 (fun j => osV j i) ∧
      ∀ j < 5, (osV j i).natAbs ≤ 33554432) := by
  simpa only [osDualCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq, decide_eq_true_eq, osSum_spec] using osDualTest

private theorem osFold_sum (f : ℕ → ℕ → ℤ) :
    osFold5 (fun j => ∑ i ∈ range 171, f i j) =
      ∑ i ∈ range 171, osFold5 (f i) := by
  simp only [osFold5, mul_sum, ← sum_add_distrib]

theorem osSparse_proj {a : ℕ} (ha : a ≤ otU) :
    osSparse 171 a = osFold5 (osProj (otRow a)) := by
  have hall : (∑ i ∈ range 171, osFold5 (fun j => osV j i)) = 0 := by
    rw [← osFold_sum (fun i j => osV j i)]
    have hh := osDualFacts.1
    simp only [osFold5,hh 0 (by decide),hh 1 (by decide),hh 2 (by decide),
      hh 3 (by decide),hh 4 (by decide),mul_zero,add_zero]
  have hlt : a < 2^171 := lt_of_le_of_lt ha (by decide)
  rw [osSparse_sum 171 a le_rfl hlt]
  conv_lhs =>
    rw [← add_zero (∑ i ∈ range 171, if a.testBit i then osWeight i else 0)]
    rhs
    rw [← hall]
  rw [← sum_add_distrib]
  change _ = osFold5 (fun j => ∑ i ∈ range 171, if i ∈ otRow a then -osV j i else osV j i)
  rw [osFold_sum (fun i j => if i ∈ otRow a then -osV j i else osV j i)]
  refine sum_congr rfl fun i hi => ?_
  have hl := mem_range.mp hi
  simp only [(osDualFacts.2 i hl).1, otMem,hl,true_and,osFold5]
  split <;> ring

theorem osProj_small (C : Finset ℕ) (j : ℕ) (hj : j < 5) :
    (osProj C j).natAbs ≤ 10000000000 := by
  let g (i : ℕ) := if i ∈ C then -osV j i else osV j i
  have hlo : ∑ _i ∈ range 171, (-33554432 : ℤ) ≤ ∑ i ∈ range 171, g i := by
    refine sum_le_sum fun i hi => ?_
    have := (osDualFacts.2 i (mem_range.mp hi)).2 j hj
    dsimp only [g]
    split <;> omega
  have hhi : ∑ i ∈ range 171, g i ≤ ∑ _i ∈ range 171, (33554432 : ℤ) := by
    refine sum_le_sum fun i hi => ?_
    have := (osDualFacts.2 i (mem_range.mp hi)).2 j hj
    dsimp only [g]
    split <;> omega
  rw [sum_const,card_range,nsmul_eq_mul] at hlo hhi
  change (∑ i ∈ range 171, g i).natAbs ≤ 10000000000
  omega

theorem osFold_inj {f g : ℕ → ℤ} (h : osFold5 f = osFold5 g)
    (hf : ∀ j < 5, (f j).natAbs ≤ 10000000000)
    (hg : ∀ j < 5, (g j).natAbs ≤ 10000000000) :
    ∀ j < 5, f j = g j := by
  unfold osFold5 at h
  have h0 : f 0 = g 0 := by
    have := hf 0 (by decide)
    have := hg 0 (by decide)
    omega
  have h1 : f 1 = g 1 := by
    have := hf 1 (by decide)
    have := hg 1 (by decide)
    omega
  have h2 : f 2 = g 2 := by
    have := hf 2 (by decide)
    have := hg 2 (by decide)
    omega
  have h3 : f 3 = g 3 := by
    have := hf 3 (by decide)
    have := hg 3 (by decide)
    omega
  have h4 : f 4 = g 4 := by omega
  intro j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> assumption

theorem osProj_old {i : ℕ} (hi : i < 171) (j : ℕ) (hj : j < 5) :
    osProj (ouRow i) j = if i = osCol j then -13183760 else 0 := by
  have h := osOldTest
  simp only [osOldCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hu,hp⟩ := h i hi
  rw [osSparse_proj hu] at hp
  exact osFold_inj hp (osProj_small _) (fun _ _ => by split <;> decide) j hj

theorem osThin (T : Finset (Finset ℕ)) (hT : T.card ≤ 4) :
    ∃ v : Fin 5 → ℝ, v ≠ 0 ∧ ∀ C ∈ T, osOK C v := by
  let φ : (Fin 5 → ℝ) →ₗ[ℝ] (↥T → ℝ) := {
    toFun := fun v C => ∑ j : Fin 5, (osProj C.val j : ℝ) * v j
    map_add' := by
      intro v w
      funext C
      simp only [Pi.add_apply, mul_add, sum_add_distrib]
    map_smul' := by
      intro r v
      funext C
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
      exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  }
  by_contra h
  have hi : Function.Injective φ := by
    intro v w hvw
    by_contra hne
    apply h
    refine ⟨v-w,sub_ne_zero.mpr hne,fun C hC => ?_⟩
    change φ (v-w) ⟨C,hC⟩ = 0
    rw [map_sub,hvw,sub_self]
    rfl
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at hle
  omega

private noncomputable def osLift (v : Fin 5 → ℝ) (i : ℕ) : ℝ :=
  ∑ j : Fin 5, (osV j i : ℝ) * v j

private theorem osLift_ok (C : Finset ℕ) (v : Fin 5 → ℝ) :
    ouLin C (osLift v) = 0 ↔ osOK C v := by
  unfold ouLin osLift osOK osProj
  simp only [Int.cast_sum,sum_mul]
  conv_rhs => lhs; rw [sum_comm]
  refine iff_of_eq (congrArg (fun y : ℝ => y = 0) ?_)
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ C
  · simp only [h,ite_true,Int.cast_neg,neg_mul,sum_neg_distrib]
  · simp only [h,ite_false]

private theorem osLift_inj (v : Fin 5 → ℝ) (h : ∀ x ∈ otD, osLift v x = 0) :
    v = 0 := by
  funext j
  have hlt : osCol j < 171 := by
    unfold osCol
    split_ifs <;> decide
  have hinj : ∀ k l : Fin 5, osCol k = osCol l → k = l := by decide +kernel
  have ho : osOK (ouRow (osCol j)) v := by
    rw [← osLift_ok]
    unfold ouLin
    refine sum_eq_zero fun x hx => ?_
    rw [h x hx]
    simp
  unfold osOK at ho
  rw [sum_eq_single_of_mem j (mem_univ j)] at ho
  · rw [osProj_old hlt j j.isLt,ite_eq_left rfl] at ho
    exact (mul_eq_zero.mp ho).resolve_left (by norm_num)
  · intro l _ hlj
    have hne : osCol j ≠ osCol l := fun e => hlj (hinj j l e).symm
    rw [osProj_old hlt l l.isLt,ite_eq_right hne,Int.cast_zero,zero_mul]

theorem osZero_ok {a : ℕ} (ha : a ≤ otU) : osZero a = true ↔ osIsZero (otRow a) := by
  rw [osZero,beq_iff_eq,osSparse_proj ha]
  constructor
  · intro h
    exact osFold_inj (g := fun _ => 0) h (osProj_small _) (fun _ _ => by decide)
  · intro h
    simp only [osFold5,h 0 (by decide),h 1 (by decide),h 2 (by decide),
      h 3 (by decide),h 4 (by decide),mul_zero,add_zero]

private theorem osDeleteOK (C : Finset ℕ) (hc : C ∈ otB)
    (hm : C ∉ osTri) (v : Fin 5 → ℝ) : osOK C v := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  have hil := mem_range.mp hi
  have h37 : i ≠ 37 := by
    rintro rfl
    exact hm (mem_insert_self _ _)
  have h117 : i ≠ 117 := by
    rintro rfl
    exact hm (mem_insert_of_mem (mem_insert_self _ _))
  have h167 : i ≠ 167 := by
    rintro rfl
    exact hm (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  unfold osOK
  refine sum_eq_zero fun j _ => ?_
  have hij : i ≠ osCol j := by
    unfold osCol
    split_ifs <;> omega
  rw [osProj_old (by omega) j j.isLt,ite_eq_right hij,Int.cast_zero,zero_mul]

private theorem osZero_eq {C : Finset ℕ} (hc : osIsZero C) (v : Fin 5 → ℝ) :
    osOK C v := by
  refine sum_eq_zero fun j _ => ?_
  rw [hc j j.isLt,Int.cast_zero,zero_mul]

theorem osRank5 (G : Finset (Finset ℕ)) (hg : G.card ≤ 6)
    (hf : osFull ((otB \ osTri) ∪ G)) {A B : Finset ℕ}
    (ha : A ∈ G) (hb : B ∈ G) (za : osIsZero A) (zb : osIsZero B) : A = B := by
  by_contra hne
  have hb' : B ∈ G.erase A := mem_erase.mpr ⟨fun e => hne e.symm,hb⟩
  have ht : ((G.erase A).erase B).card ≤ 4 := by
    rw [card_erase_of_mem hb',card_erase_of_mem ha]
    omega
  obtain ⟨v,hv,hT⟩ := osThin _ ht
  apply hv
  apply osLift_inj
  apply hf (osLift v)
  intro C hC
  rw [osLift_ok]
  rcases mem_union.mp hC with h|h
  · obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    exact osDeleteOK C h1 h2 v
  · by_cases hA : C = A
    · subst C
      exact osZero_eq za v
    by_cases hB : C = B
    · subst C
      exact osZero_eq zb v
    exact hT C (mem_erase.mpr ⟨hB,mem_erase.mpr ⟨hA,h⟩⟩)

private def osSeen (H : Finset (Finset ℕ)) (x y z : ℕ) : Prop :=
  ∃ C ∈ H, osTest (otCode C) x y z = true

private def osCheck (x y z i : ℕ) : Bool :=
  decide (x < 171 ∧ y < 171 ∧ z < 171 ∧ y < z ∧ x ≠ y ∧ x ≠ z) &&
  (List.range 169).all fun j => !(osTest (otOld j) x y z) || j == i

private theorem osNeBool (x y : Bool) :
    (x != y) = true ↔ (x = true ↔ ¬ y = true) := by
  cases x <;> cases y <;> decide

private theorem osMember {P : Finset ℕ → Prop} {M : Finset (Finset ℕ)} {C : Finset ℕ}
    (h : letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
      C ∈ M.filter P) : C ∈ M ∧ P C := by
  letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
  exact mem_filter.mp h

private theorem osSeenOf (H : Finset (Finset ℕ)) (hs : otSep (otB ∪ H))
    (hv : ∀ i ∈ H, otValid i) (x y z i : ℕ) (ht : osCheck x y z i = true) :
    osSeen H x y z := by
  simp only [osCheck,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hx,hy,hz,hyz,hxy,hxz⟩,hi⟩ := ht
  have hm (a : ℕ) (hh : (x ∈ otRow a ↔ y ∉ otRow a) ∧
      (x ∈ otRow a ↔ z ∉ otRow a)) : osTest a x y z = true := by
    simp only [otMem,hx,hy,hz,true_and] at hh
    rwa [osTest,Bool.and_eq_true,osNeBool,osNeBool]
  have hl := hs x y x z hx hy hx hz (.inl ⟨rfl,hyz,hxy,hxz⟩)
  by_contra hf
  have bad : 2 ≤ ({ouRow i} : Finset (Finset ℕ)).card := by
    refine hl.trans (card_le_card ?_)
    intro C hC
    obtain ⟨hc,hh⟩ := osMember hC
    rw [ite_eq_left (rfl : x = x)] at hh
    rcases mem_union.mp hc with h|h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have h0 := hm (otOld j) hh
      have hj' := List.all_eq_true.mp hi j (List.mem_range.mpr (mem_range.mp hj))
      simp [h0] at hj'
      exact mem_singleton.mpr (congrArg ouRow hj')
    · exfalso
      apply hf
      refine ⟨C,h,hm (otCode C) ?_⟩
      rwa [otCode_row (hv C h).1]
  simp at bad

private theorem osOnly (H : Finset (Finset ℕ)) (r : Finset ℕ) (j : ℕ)
    (h : ¬ ∃ C ∈ H.erase r, osGroup (otCode C) j = true)
    {x y z : ℕ} (hs : osSeen H x y z)
    (ht : ∀ a, osTest a x y z = true → osGroup a j = true) :
    (otCode r).testBit x ≠ (otCode r).testBit y ∧
    (otCode r).testBit x ≠ (otCode r).testBit z := by
  obtain ⟨C,hC,hh⟩ := hs
  have e : C = r := by
    by_contra he
    exact h ⟨C,mem_erase.mpr ⟨he,hC⟩,ht _ hh⟩
  subst C
  simpa only [osTest,Bool.and_eq_true,bne_iff_ne] using hh

private theorem osChain {x y z : Bool} (h : x ≠ y) (g : y ≠ z) : x = z := by
  cases x <;> cases y <;> cases z <;> simp_all

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem osForced (H : Finset (Finset ℕ)) (r : Finset ℕ)
    (hs : otSep (otB ∪ H)) (hv : ∀ i ∈ H, otValid i) :
    (∃ A ∈ H.erase r, osGroup (otCode A) 0 = true) ∧
    (∃ B ∈ H.erase r, osGroup (otCode B) 1 = true) ∧
    (∃ C ∈ H.erase r, osGroup (otCode C) 2 = true) := by
  have t706 := osSeenOf H hs hv 158 112 127 18 (by decide +kernel)
  have t710 := osSeenOf H hs hv 158 112 148 18 (by decide +kernel)
  have t761 := osSeenOf H hs hv 148 127 153 35 (by decide +kernel)
  have t634 := osSeenOf H hs hv 148 99 100 22 (by decide +kernel)
  have t644 := osSeenOf H hs hv 164 99 121 13 (by decide +kernel)
  have t675 := osSeenOf H hs hv 148 100 164 22 (by decide +kernel)
  have t562 := osSeenOf H hs hv 169 81 134 11 (by decide +kernel)
  have t563 := osSeenOf H hs hv 169 81 139 11 (by decide +kernel)
  have t665 := osSeenOf H hs hv 148 100 134 6 (by decide +kernel)
  have t709 := osSeenOf H hs hv 158 112 139 18 (by decide +kernel)
  refine ⟨?_,?_,?_⟩
  · by_contra h
    have a := osOnly H r 0 h t706 (fun _ ht => by simp [osGroup,ht])
    have b := osOnly H r 0 h t710 (fun _ ht => by simp [osGroup,ht])
    have c := osOnly H r 0 h t761 (fun _ ht => by simp [osGroup,ht])
    exact b.2 (osChain a.2 c.1.symm)
  · by_contra h
    have a := osOnly H r 1 h t634 (fun _ ht => by simp [osGroup,ht])
    have b := osOnly H r 1 h t644 (fun _ ht => by simp [osGroup,ht])
    have c := osOnly H r 1 h t675 (fun _ ht => by simp [osGroup,ht])
    exact c.2 (osChain a.1 b.1.symm)
  · by_contra h
    have a := osOnly H r 2 h t562 (fun _ ht => by simp [osGroup,ht])
    have b := osOnly H r 2 h t563 (fun _ ht => by simp [osGroup,ht])
    have c := osOnly H r 2 h t665 (fun _ ht => by simp [osGroup,ht])
    have d := osOnly H r 2 h t709 (fun _ ht => by simp [osGroup,ht])
    have e := osOnly H r 2 h t710 (fun _ ht => by simp [osGroup,ht])
    exact e.2 ((osChain d.2 b.2.symm).trans (osChain a.2 c.2.symm))

private theorem osRuleHit (a : ℕ) (h : osRule a = true)
    (e : osGroup a 0 = true ∨ osGroup a 1 = true ∨ osGroup a 2 = true) :
    osZero a = true ∧ ¬ (osGroup a 0 = true ∧ osGroup a 1 = true ∧ osGroup a 2 = true) := by
  unfold osRule at h
  cases hx : osGroup a 0 <;> cases hy : osGroup a 1 <;> cases hz : osGroup a 2 <;>
    simp_all

theorem osTwoOf
    (hproj : ∀ {a : ℕ}, a ≤ otU → (osZero a = true ↔ osIsZero (otRow a)))
    (H : Finset (Finset ℕ)) (r : Finset ℕ)
    (hs : otSep (otB ∪ H)) (hv : ∀ i ∈ H, otValid i)
    (ht : ∀ i ∈ H.erase r, osRule (otCode i) = true) :
    ∃ A ∈ H.erase r, ∃ B ∈ H.erase r, A ≠ B ∧ osIsZero A ∧ osIsZero B := by
  obtain ⟨⟨A,ha,ha'⟩,⟨B,hb,hb'⟩,⟨C,hc,hc'⟩⟩ := osForced H r hs hv
  have pa := osRuleHit _ (ht A ha) (.inl ha')
  have pb := osRuleHit _ (ht B hb) (.inr (.inl hb'))
  have pc := osRuleHit _ (ht C hc) (.inr (.inr hc'))
  have zero (D) (hD : D ∈ H.erase r) (hz : osZero (otCode D) = true) : osIsZero D := by
    have h := (hproj (otCode_bound D)).mp hz
    rwa [otCode_row (hv D (mem_erase.mp hD).2).1] at h
  by_cases e : A = B
  · subst B
    have ne : A ≠ C := by
      rintro rfl
      exact pa.2 ⟨ha',hb',hc'⟩
    exact ⟨A,ha,C,hc,ne,zero A ha pa.1,zero C hc pc.1⟩
  · exact ⟨A,ha,B,hb,e,zero A ha pa.1,zero B hb pb.1⟩
