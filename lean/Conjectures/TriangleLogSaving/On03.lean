import Mathlib

import Conjectures.TriangleLogSaving.Of05.Failures

namespace FourTests
open Finset OA07Frame OF02Frame OF05

abbrev Family := Finset (Finset ℕ)
abbrev Signal := (ℕ → ℝ) → Prop
abbrev Pair := ℕ × ℕ
def row (x : Pair) : Finset ℕ := {x.1, x.2}
def rowsOf (L : List Pair) : Family := (L.map row).toFinset

def pat (i : Fin 20) : Pattern :=
  patterns[i.val]'(by have h : patterns.length = 20 := by decide
                      rw [h]; exact i.isLt)
lemma pat_mem (i : Fin 20) : pat i ∈ patterns := List.getElem_mem _
lemma pat_all {p : Pattern} (hp : p ∈ patterns) : ∃ i : Fin 20, pat i = p := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
  have h : patterns.length = 20 := by decide
  exact ⟨⟨i, h ▸ hi⟩,rfl⟩

def admitPair (x : Pair) : Bool :=
  decide (x.1 < x.2 ∧ x.2 < 171) && cutOKPair x.1 x.2

open scoped Classical
noncomputable section

def both (f : Signal) := (∀ w, posS w → f w) ∧ (∀ w, f w → goodS w)
def active (f : Signal) (H : Family) :=
  ∀ C ∈ H, C ∈ cutsS ∧ injS f (insert C oldS)
def test (f : Signal) (H : Family) (e : ℕ) :=
  injS f (oldS.erase (R e) ∪ H)

lemma dense_pos : both posS := ⟨fun _ h => h,fun _ h => goodS_of_posS h⟩
lemma dense_good : both goodS := ⟨fun _ h => goodS_of_posS h,fun _ h => h⟩

lemma pair_spec {x : Pair} (hx : admitPair x = true) :
    (x.1 ∈ D ∧ x.2 ∈ D ∧ x.1 < x.2) ∧ row x ∈ cutsS ∧ okPos (row x) := by
  simp only [admitPair, cutOKPair, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.not_eq_true'] at hx
  obtain ⟨⟨hab,hb⟩,⟨⟨⟨hA,hB⟩,ho⟩,hP⟩⟩ := hx
  have ha' : x.1 ∈ D := mem_range.mpr (lt_trans hab hb)
  have hb' : x.2 ∈ D := mem_range.mpr hb
  have hn := ne_of_lt hab
  refine ⟨⟨ha',hb',hab⟩, mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨pair_sub ha' hb',card_pair hn⟩, (enc_pair_iff ha' hb' hn).mpr ⟨hA,hB⟩, ?_⟩,
    (okPosPair_iff hn).mp hP⟩
  intro hh
  have hpos := (oldPair_iff (b := x.2) ha').mpr hh
  rw [ho] at hpos
  exact Bool.false_ne_true hpos

lemma asPair {f : Signal} (hf : both f) {H : Family} (h : active f H)
    {C : Finset ℕ} (hc : C ∈ H) : ∃ x, admitPair x = true ∧ row x = C := by
  obtain ⟨hC,hi⟩ := h C hc
  have hp := (posS_iff hC).mp (fun w v hw hv => hi w v (hf.1 _ hw) (hf.1 _ hv))
  obtain ⟨hd,henc,hno⟩ := mem_filter.mp hC
  obtain ⟨hd,hcard⟩ := mem_powersetCard.mp hd
  obtain ⟨a,b,hn,rfl⟩ := card_eq_two.mp hcard
  have hs : ∃ a' b' : ℕ, a' < b' ∧ ({a',b'} : Finset ℕ) = {a,b} := by
    rcases hn.lt_or_gt with hlt|hlt
    · exact ⟨a,b,hlt,rfl⟩
    · exact ⟨b,a,hlt,pair_comm _ _⟩
  obtain ⟨u,v,huv,hh⟩ := hs
  refine ⟨(u,v),?_,hh⟩
  rw [← hh] at hd henc hno hp
  have hu := hd (mem_insert_self u _)
  have hv := hd (mem_insert_of_mem (mem_singleton_self v))
  have hne := ne_of_lt huv
  obtain ⟨hA,hB⟩ := (enc_pair_iff hu hv hne).mp henc
  have ho : oldPair u v = false := Bool.eq_false_iff.mpr (fun hz => hno ((oldPair_iff hu).mp hz))
  simp only [admitPair,cutOKPair,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true']
  exact ⟨⟨huv,mem_range.mp hv⟩,⟨⟨⟨hA,hB⟩,ho⟩,(okPosPair_iff hne).mpr hp⟩⟩

end

def small : Finset ℕ := Icc 44 46
def Zs : Finset ℕ := Icc 53 55
def T : Finset ℕ := Icc 56 58
def extraT : Finset ℕ := Icc 35 37
def U : Finset ℕ := Icc 16 19 ∪ Icc 26 28 ∪ Icc 38 40
def V₁ : Finset ℕ := Icc 29 31
def V₂ : Finset ℕ := Icc 32 34 ∪ {42} ∪ Icc 59 61
def V : Finset ℕ := V₁ ∪ V₂

def wt16 (x : ℕ) : ℤ :=
  if x = 52 then 17200 else if x ∈ small ∨ x = 50 then 300 else 100

def wt3 (z x : ℕ) : ℤ :=
  if x = 7 then 168000 else if x = 5 ∨ x = z then 2000 else 1000

def delta (i : Fin 20) (a b : ℕ) := (pat i).d a + (pat i).d b

def screen (a b : ℕ) : Bool :=
  !admitPair (a,b) || passes (pat 3) a b ||
    decide ((delta 18 a b = 0 ∨ (a = 7 ∧ b ∈ Zs)) ∧
      (delta 6 a b = 0 ∨ (a ∈ small ∧ b ∈ T) ∨ (a ∈ extraT ∧ b ∈ small)) ∧
      (delta 16 a b = 0 ∨ wt16 a + wt16 b = 17500 ∨ (a ∈ U ∧ b ∈ small)) ∧
      (delta 11 a b = 0 ∨ (a ∈ V ∧ b ∈ small) ∨ (b ∈ V ∧ a ∈ small)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 220000000 in
lemma screen_ok : (List.range 171).all (fun a =>
    (List.range 171).all (fun b => screen a b)) = true := by decide +kernel

open scoped Classical
noncomputable section

variable {f : Signal} {H : Family}

lemma survived {e : ℕ} (he : e ∈ I) {w v : ℕ → ℝ}
    (hl : ∀ C ∈ oldS.erase (R e) ∪ H, linS C w ^ 2 = linS C v ^ 2) :
    RowsAgree e w v := by
  intro i hi
  rw [← readout, ← readout]
  obtain ⟨hn, hm⟩ := mem_erase.mp hi
  exact hl _ (mem_union_left _ (mem_erase.mpr
    ⟨fun h => hn (distinct hm he h),mem_image_of_mem R hm⟩))

lemma use_match {e : ℕ} (he : e ∈ I) (hf : both f) (ha : active f H)
    (hne : H.Nonempty) (h : ¬ test f H e) :
    ∃ i : Fin 20, (pat i).er = e ∧
      ∀ x : Pair, admitPair x = true → row x ∈ H → passes (pat i) x.1 x.2 = false := by
  unfold test injS at h
  push Not at h
  obtain ⟨w,v,hw,hv,hl,hn⟩ := h
  obtain ⟨p,hp,heq,hr,hflip⟩ := match_pattern he (hf.2 w hw) (hf.2 v hv) hn (survived he hl)
  have her : p.er = e := by
    apply heq.resolve_right
    intro h179
    obtain ⟨C,hC⟩ := hne
    apply hn ((ha C hC).2 w v hw hv ?_)
    intro Y hY
    rcases mem_insert.mp hY with rfl|ho
    · exact hl _ (mem_union_right _ hC)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ho
    rw [linS,linS,readout,readout]
    have hj' : j < 179 := mem_range.mp hj
    exact hr j (mem_erase.mpr ⟨by omega,hj⟩)
  obtain ⟨i,rfl⟩ := pat_all hp
  refine ⟨i,her,fun x hx hC => Bool.eq_false_iff.mpr fun ht => ?_⟩
  obtain ⟨hx₁,hx₂,hlt⟩ := (pair_spec hx).1
  exact rules_out hp hx₁ hx₂ (ne_of_lt hlt) ht (hf.2 w hw) (hf.2 v hv) hn hr hflip
    (hl _ (mem_union_right _ hC))

lemma violate (hf : both f) {p : Pattern} {w v : ℕ → ℝ}
    (hw : posS w) (hv : posS v) (hne : ¬ eqDS w v)
    (hrow : RowsAgree p.er w v)
    (hrest : ∀ C ∈ H, linS C w ^ 2 = linS C v ^ 2) : ¬ test f H p.er := by
  intro h
  apply hne (h w v (hf.1 _ hw) (hf.1 _ hv) ?_)
  intro C hC
  rcases mem_union.mp hC with ho | ht
  · obtain ⟨hn,hm⟩ := mem_erase.mp ho
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    rw [linS,linS,readout,readout]
    exact hrow _ (mem_erase.mpr ⟨fun eq => hn (congrArg R eq),hi⟩)
  · exact hrest C ht

def amt (i : Fin 20) (C : Finset ℕ) : ℤ := ∑ x ∈ C, (pat i).d x

lemma nonzero_required (hf : both f) (ha : active f H)
    (i : Fin 20) (ht : test f H (pat i).er) :
    ∃ C ∈ H, amt i C ≠ 0 := by
  by_contra! hz
  have hp := pat_mem i
  obtain ⟨_,_,w,v,hw,hv,hn,hs,hf',_⟩ := OF01Proof.pos_witness_of_mem_P20 (index_ok hp)
  obtain ⟨c,_,hd⟩ := scaled hp hn hf'
  refine violate (p := pat i) hf hw hv hn hs ?_ ht
  intro C hC
  obtain ⟨x,hx,rfl⟩ := asPair hf ha hC
  obtain ⟨h1,h2,hlt⟩ := (pair_spec hx).1
  have h0 := hz _ hC
  rw [amt,row,sum_pair (ne_of_lt hlt)] at h0
  have eq := pair_delta (verified_mem hp) h1 h2 (ne_of_lt hlt) hd
  rw [h0,Int.cast_zero,mul_zero] at eq
  exact congrArg (fun u : ℝ => u^2) (sub_eq_zero.mp eq)

def checkMass (i : Fin 20) (m : ℕ → ℤ) : Bool :=
  (List.range 171).all (fun x => decide (|(pat i).d x| < m x)) &&
  (pat i).flips.all fun j => 2 * part m j == total m

set_option maxRecDepth 8192 in
lemma check16 : checkMass 16 wt16 = true ∧ total wt16 = 35000 := by decide +kernel

set_option maxRecDepth 8192 in
lemma check3 : ∀ z ∈ Zs, checkMass 3 (wt3 z) = true ∧ total (wt3 z) = 340000 := by
  decide +kernel

-- As in OF05.mass_bad, add and subtract the verified direction.
-- Here the strict inequalities put both witnesses in the positive domain.
lemma mass_failure (hf : both f) (ha : active f H) (i : Fin 20) (m : ℕ → ℤ)
    (hc : checkMass i m = true)
    (hz : ∀ C ∈ H, amt i C = 0 ∨ 2 * (∑ x ∈ C, m x) = total m) :
    ¬ test f H (pat i).er := by
  let p := pat i
  let w := realVec m + realVec p.d
  let v := realVec m - realVec p.d
  have h := verified_mem (pat_mem i)
  simp only [checkMass,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    decide_eq_true_eq,beq_iff_eq] at hc
  have hd (x : ℕ) (hx : x ∈ D) : |(p.d x : ℝ)| < (m x : ℝ) := by
    exact_mod_cast hc.1 x (mem_range.mp hx)
  have hw : posS w := by
    intro x hx
    change 0 < (m x : ℝ) + (p.d x : ℝ)
    linarith only [(abs_lt.mp (hd x hx)).1]
  have hv : posS v := fun x hx => sub_pos.mpr (abs_lt.mp (hd x hx)).2
  have hn : ¬ eqDS w v := by
    intro heq
    have hpt := h.2.2.2.1
    have hz' : ∑ x ∈ R p.pivot, realVec p.d x = 0 := by
      apply sum_eq_zero
      intro x hx
      have ht : realVec m x + realVec p.d x = realVec m x - realVec p.d x :=
        heq x (inside _ hx)
      linarith
    rw [real_part _ (mem_range.mpr hpt.1)] at hz'
    exact hpt.2 (Int.cast_injective hz')
  apply violate (p := pat i) hf hw hv hn
  · intro j hj
    obtain ⟨hnj,hjI⟩ := mem_erase.mp hj
    have hw' : score w j = score (realVec m) j + score (realVec p.d) j := by
      simp only [w, score, Pi.add_apply, sum_add_distrib]
      ring
    have hv' : score v j = score (realVec m) j - score (realVec p.d) j := by
      simp only [v, score, Pi.sub_apply, sum_sub_distrib]
      ring
    rw [hw',hv']
    rcases (h.2.2.1 j (mem_range.mp hjI)).resolve_left hnj with hf' | hz'
    · have hm : 2 * part m j = total m := hc.2 j hf'
      have hm' : score (realVec m) j = 0 := by
        rw [score,real_sum,real_part _ hjI, ← hm]
        push_cast
        ring
      rw [hm']; ring
    · have h0 : score (realVec (pat i).d) j = 0 := by
        rw [score,real_sum,real_part _ hjI,h.1,hz']
        norm_num
      change score (realVec p.d) j = 0 at h0
      rw [h0]; ring
  · intro C hC
    obtain ⟨x,hx,rfl⟩ := asPair hf ha hC
    obtain ⟨ha',hb',hlt⟩ := (pair_spec hx).1
    have hne := ne_of_lt hlt
    apply sq_eq_sq_iff_eq_or_eq_neg.mpr
    rw [row,linS,linS,lin_eq_score_gen _ (pair_sub ha' hb'),lin_eq_score_gen _ (pair_sub ha' hb')]
    simp only [w,v,Pi.add_apply,Pi.sub_apply,sum_add_distrib,sum_sub_distrib]
    rw [real_sum m, real_sum p.d, sum_pair hne, sum_pair hne]
    have h0 : total p.d = 0 := h.1
    rw [h0]
    rcases hz _ hC with hd'|hm'
    · left
      rw [amt,row,sum_pair hne] at hd'
      have hd'' : realVec p.d x.1 + realVec p.d x.2 = 0 := by
        change ((pat i).d x.1 : ℝ) + ((pat i).d x.2 : ℝ) = 0
        exact_mod_cast hd'
      rw [hd'']; norm_num
    · right
      rw [row,sum_pair hne] at hm'
      rw [← hm']
      simp only [realVec,Int.cast_mul,Int.cast_ofNat,Int.cast_add]
      ring

lemma er104 : ∀ i : Fin 20, (pat i).er = 104 ↔ i = 3 := by decide +kernel

def sole (f : Signal) (H : Family) :=
  ¬ test f H 104 ∧ ∀ e ∈ I, e ≠ 104 → test f H e

lemma screen_spec (hf : both f) (ha : active f H) (hn : H.Nonempty)
    (hs : sole f H) {x : Pair} (hx : admitPair x = true) (hc : row x ∈ H) :
    (delta 18 x.1 x.2 = 0 ∨ (x.1 = 7 ∧ x.2 ∈ Zs)) ∧
    (delta 6 x.1 x.2 = 0 ∨ (x.1 ∈ small ∧ x.2 ∈ T) ∨ (x.1 ∈ extraT ∧ x.2 ∈ small)) ∧
    (delta 16 x.1 x.2 = 0 ∨ wt16 x.1 + wt16 x.2 = 17500 ∨ (x.1 ∈ U ∧ x.2 ∈ small)) ∧
    (delta 11 x.1 x.2 = 0 ∨ (x.1 ∈ V ∧ x.2 ∈ small) ∨ (x.2 ∈ V ∧ x.1 ∈ small)) := by
  obtain ⟨i,he,hp⟩ := use_match (e := 104) (by decide) hf ha hn hs.1
  obtain rfl := (er104 i).mp he
  obtain ⟨h1,h2,_⟩ := (pair_spec hx).1
  have hh := List.all_eq_true.mp (List.all_eq_true.mp screen_ok x.1 (List.mem_range.mpr
    (mem_range.mp h1))) x.2 (List.mem_range.mpr (mem_range.mp h2))
  simpa only [screen, Prod.mk.eta, hx, hp x hx hc, Bool.not_true, Bool.false_or,
    decide_eq_true_eq] using hh

lemma delta_nz (hf : both f) (ha : active f H) (hs : sole f H)
    (i : Fin 20) (hi : (pat i).er ∈ I ∧ (pat i).er ≠ 104) :
    ∃ x : Pair, admitPair x = true ∧ row x ∈ H ∧ delta i x.1 x.2 ≠ 0 := by
  obtain ⟨C,hC,hne⟩ := nonzero_required hf ha i (hs.2 _ hi.1 hi.2)
  obtain ⟨x,hx,rfl⟩ := asPair hf ha hC
  rw [amt,row,sum_pair (ne_of_lt (pair_spec hx).1.2.2)] at hne
  exact ⟨x,hx,hC,hne⟩

lemma takeZ (hf : both f) (ha : active f H) (hn : H.Nonempty) (hs : sole f H) :
    ∃ z ∈ Zs, ({7,z} : Finset ℕ) ∈ H := by
  obtain ⟨x,hx,hC,hne⟩ := delta_nz hf ha hs 18 (by decide +kernel)
  obtain ⟨h,hz⟩ := (screen_spec hf ha hn hs hx hC).1.resolve_left hne
  rw [row,h] at hC
  exact ⟨_,hz,hC⟩

lemma takeT (hf : both f) (ha : active f H) (hn : H.Nonempty) (hs : sole f H) :
    ∃ a ∈ small, ∃ t ∈ T ∪ extraT, ({a,t} : Finset ℕ) ∈ H := by
  obtain ⟨x,hx,hC,hne⟩ := delta_nz hf ha hs 6 (by decide +kernel)
  rcases (screen_spec hf ha hn hs hx hC).2.1.resolve_left hne with ⟨h,h'⟩ | ⟨h,h'⟩
  · exact ⟨_,h,_,mem_union_left _ h',hC⟩
  · rw [row,pair_comm] at hC
    exact ⟨_,h',_,mem_union_right _ h,hC⟩

lemma takeV (hf : both f) (ha : active f H) (hn : H.Nonempty) (hs : sole f H) :
    ∃ c ∈ small, ∃ v ∈ V, ({c,v} : Finset ℕ) ∈ H := by
  obtain ⟨x,hx,hC,hne⟩ := delta_nz hf ha hs 11 (by decide +kernel)
  rcases (screen_spec hf ha hn hs hx hC).2.2.2.resolve_left hne with ⟨h,h'⟩ | ⟨h,h'⟩
  · rw [row,pair_comm] at hC
    exact ⟨_,h',_,h,hC⟩
  · exact ⟨_,h',_,h,hC⟩

lemma takeU (hf : both f) (ha : active f H) (hn : H.Nonempty) (hs : sole f H) :
    ∃ b ∈ small, ∃ u ∈ U, ({b,u} : Finset ℕ) ∈ H := by
  by_contra! hno
  apply mass_failure hf ha 16 wt16 check16.1 _ (hs.2 _ (by decide +kernel) (by decide +kernel))
  intro C hc
  obtain ⟨x,hx,rfl⟩ := asPair hf ha hc
  have hl := ne_of_lt (pair_spec hx).1.2.2
  rw [amt,row,sum_pair hl,sum_pair hl,check16.2]
  rcases (screen_spec hf ha hn hs hx hc).2.2.1 with hd|hw|⟨hu,hb⟩
  · exact Or.inl hd
  · right; rw [hw]; norm_num
  · rw [row,pair_comm] at hc
    exact (hno _ hb _ hu hc).elim

end

def comb (z t u v a b c : ℕ) : Family :=
  {{7,z},{a,t},{b,u},{c,v}}

def link (u v : ℕ) :=
  (u ∈ U ∧ v ∈ V₁) ∨ (u ∈ Icc 26 28 ∧ v ∈ V₂)

def slot (C : Finset ℕ) : ℕ :=
  ∑ n ∈ C, if n ∈ Zs then 1 else if n ∈ (T ∪ extraT) then 2 else if n ∈ U then 3
    else if n ∈ V then 4 else 0

lemma slots :
    (∀ z ∈ Zs, slot {7,z} = 1) ∧
    (∀ a ∈ small, ∀ t ∈ T ∪ extraT, slot {a,t} = 2) ∧
    (∀ a ∈ small, ∀ u ∈ U, slot {a,u} = 3) ∧
    (∀ a ∈ small, ∀ v ∈ V, slot {a,v} = 4) := by decide +kernel

lemma comb_card {z t u v a b c : ℕ} (hz : z ∈ Zs) (ht : t ∈ T ∪ extraT)
    (hu : u ∈ U) (hv : v ∈ V) (ha : a ∈ small) (hb : b ∈ small) (hc : c ∈ small) :
    (comb z t u v a b c).card = 4 := by
  have h1 := slots.1 z hz
  have h2 := slots.2.1 a ha t ht
  have h3 := slots.2.2.1 b hb u hu
  have h4 := slots.2.2.2 c hc v hv
  have h12 : ({7,z} : Finset ℕ) ∉ ({ {a,t},{b,u},{c,v} } : Family) := by
    simp only [mem_insert,mem_singleton]
    rintro (h|h|h) <;> rw [h] at h1 <;> omega
  have h23 : ({a,t} : Finset ℕ) ∉ ({ {b,u},{c,v} } : Family) := by
    simp only [mem_insert,mem_singleton]
    rintro (h|h) <;> rw [h] at h2 <;> omega
  have h34 : ({b,u} : Finset ℕ) ≠ {c,v} := by
    intro h; rw [h] at h3; omega
  rw [comb,card_insert_of_notMem h12,card_insert_of_notMem h23,card_pair h34]

lemma comb_rows {f : Signal} {H : Family} (hf : both f) (ha : active f H)
    (hn : H.card = 4) (hs : sole f H) :
    ∃ z ∈ Zs, ∃ t ∈ T ∪ extraT, ∃ u ∈ U, ∃ v ∈ V,
    ∃ a ∈ small, ∃ b ∈ small, ∃ c ∈ small, H = comb z t u v a b c := by
  have hn' : H.Nonempty := card_pos.mp (by omega)
  obtain ⟨z,hz,h1⟩ := takeZ hf ha hn' hs
  obtain ⟨a,hA,t,ht,h2⟩ := takeT hf ha hn' hs
  obtain ⟨b,hB,u,hu,h3⟩ := takeU hf ha hn' hs
  obtain ⟨c,hC,v,hv,h4⟩ := takeV hf ha hn' hs
  refine ⟨z,hz,t,ht,u,hu,v,hv,a,hA,b,hB,c,hC,Eq.symm ?_⟩
  exact eq_of_subset_of_card_le (by
    intro r hr
    simp only [comb,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> assumption)
    (by rw [hn,comb_card hz ht hu hv hA hB hC])

set_option maxRecDepth 8192 in
lemma footprints :
    (∀ z ∈ Zs, amt 5 {7,z} = 0 ∧ amt 12 {7,z} = 0 ∧ amt 19 {7,z} = 0) ∧
    (∀ a ∈ small, ∀ t ∈ extraT, amt 5 {a,t} = 0 ∧ amt 12 {a,t} = 0) ∧
    (∀ a ∈ small, ∀ t ∈ T, amt 19 {a,t} = 0) ∧
    (∀ a ∈ small, ∀ u ∈ U, (amt 5 {a,u} = 0 ∨ amt 12 {a,u} = 0) ∧
      (amt 19 {a,u} = 0 ∨ u ∈ Icc 26 28)) ∧
    (∀ a ∈ small, ∀ v ∈ V, amt 5 {a,v} = 0 ∧ amt 12 {a,v} = 0 ∧
      (amt 19 {a,v} = 0 ∨ v ∈ V₁)) := by decide +kernel

def form (H : Family) :=
  ∃ z ∈ Zs, ∃ t ∈ T, ∃ u ∈ U, ∃ v ∈ V, link u v ∧
    ∃ a ∈ small, ∃ b ∈ small, ∃ c ∈ small, H = comb z t u v a b c

lemma shape {H : Family} {f : Signal} (hf : both f) (ha : active f H)
    (hn : H.card = 4) (hs : sole f H) : form H := by
  obtain ⟨z,hz,t,ht,u,hu,v,hv,a,hA,b,hB,c,hC,rfl⟩ := comb_rows hf ha hn hs
  have testD (i : Fin 20) (hi : (pat i).er ∈ I ∧ (pat i).er ≠ 104)
      (h1 : amt i {7,z} = 0) (h2 : amt i {a,t} = 0) (h3 : amt i {b,u} = 0)
      (h4 : amt i {c,v} = 0) : False := by
    obtain ⟨C,hC',hne⟩ := nonzero_required hf ha i (hs.2 _ hi.1 hi.2)
    simp only [comb,mem_insert,mem_singleton] at hC'
    apply hne
    rcases hC' with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨cz,ce,ct,cu,cv⟩ := footprints
  obtain ⟨z5,z12,z19⟩ := cz z hz
  obtain ⟨u1,u19⟩ := cu b hB u hu
  obtain ⟨v5,v12,v19⟩ := cv c hC v hv
  have hT : t ∈ T := by
    rcases mem_union.mp ht with h|h
    · exact h
    obtain ⟨t5,t12⟩ := ce a hA t h
    rcases u1 with h|h
    · exact (testD 5 (by decide +kernel) z5 t5 h v5).elim
    · exact (testD 12 (by decide +kernel) z12 t12 h v12).elim
  have hl : link u v := by
    rcases mem_union.mp hv with h|h
    · exact Or.inl ⟨hu,h⟩
    rcases u19 with h'|h'
    · rcases v19 with h''|h''
      · exact (testD 19 (by decide +kernel) z19 (ct a hA t hT) h' h'').elim
      · exact Or.inl ⟨hu,h''⟩
    · exact Or.inr ⟨h',h⟩
  exact ⟨z,hz,t,hT,u,hu,v,hv,hl,a,hA,b,hB,c,hC,rfl⟩

def ord (a b : ℕ) : Pair := (min a b,max a b)
def usable (a b : ℕ) : Bool :=
  admitPair (ord a b) && decide (({a,b} : Finset ℕ) ≠ {88,92})
def stops (i : Fin 20) (a b : ℕ) : Bool :=
  passes (pat i) (min a b) (max a b)

lemma ord_pair (a b : ℕ) : row (ord a b) = {a,b} := by
  rcases le_total a b with h|h
  · simp [ord,row,min_eq_left h,max_eq_right h]
  · simp [ord,row,min_eq_right h,max_eq_left h,pair_comm b a]

lemma usable_spec {f : Signal} (hf : both f) {a b : ℕ} (h : usable a b = true) :
    ({a,b} : Finset ℕ) ∈ cutsS ∧ injS f (insert {a,b} oldS) := by
  obtain ⟨hx,hn⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hc,hp⟩ := (pair_spec hx).2
  rw [ord_pair] at hc hp
  have hg := (goodS_iff hc).mpr ⟨hp,of_decide_eq_true hn⟩
  exact ⟨hc,fun w v hw hv => hg w v (hf.2 _ hw) (hf.2 _ hv)⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
lemma effects :
    (∀ z ∈ Zs, usable 7 z = true ∧ 2 * (∑ x ∈ ({7,z} : Finset ℕ), wt3 z x) = 340000 ∧
      stops 18 7 z = true) ∧
    (∀ a ∈ small, ∀ t ∈ T, usable a t = true ∧ amt 3 {a,t} = 0 ∧
      ∀ i : Fin 20, i = 3 ∨ i = 11 ∨ i = 16 ∨ i = 18 ∨ i = 19 ∨ stops i a t = true) ∧
    (∀ b ∈ small, ∀ u ∈ U, usable b u = true ∧ amt 3 {b,u} = 0 ∧
      stops 16 b u = true ∧ (u ∈ Icc 26 28 → stops 19 b u = true)) ∧
    (∀ c ∈ small, ∀ v ∈ V, usable c v = true ∧ amt 3 {c,v} = 0 ∧
      stops 11 c v = true ∧ (v ∈ V₁ → stops 19 c v = true)) := by decide +kernel

lemma recover {f : Signal} {H : Family} (hf : both f) (hh : form H) :
    H.card = 4 ∧ active f H ∧ sole f H := by
  obtain ⟨z,hz,t,ht,u,hu,v,hv,hl,a,ha,b,hb,c,hc,rfl⟩ := hh
  have hsz := comb_card hz (mem_union_left extraT ht) hu hv ha hb hc
  obtain ⟨ez,et,eu,ev⟩ := effects
  obtain ⟨uz,bz,z18⟩ := ez z hz
  obtain ⟨ut,dt,tL⟩ := et a ha t ht
  obtain ⟨uu,du,u16,u19⟩ := eu b hb u hu
  obtain ⟨uv,dv,v11,v19⟩ := ev c hc v hv
  have ha' : active f (comb z t u v a b c) := by
    intro C hC
    simp only [comb,mem_insert,mem_singleton] at hC
    rcases hC with rfl|rfl|rfl|rfl
    · exact usable_spec hf uz
    · exact usable_spec hf ut
    · exact usable_spec hf uu
    · exact usable_spec hf uv
  refine ⟨hsz,ha',?_,?_⟩
  · rw [← (er104 3).mpr rfl]
    apply mass_failure hf ha' 3 (wt3 z) (check3 z hz).1
    intro C hC
    simp only [comb,mem_insert,mem_singleton] at hC
    rcases hC with rfl|rfl|rfl|rfl
    · exact Or.inr (bz.trans (check3 z hz).2.symm)
    · exact Or.inl dt
    · exact Or.inl du
    · exact Or.inl dv
  · intro e he hn
    by_contra hfail
    have hne : (comb z t u v a b c).Nonempty := card_pos.mp (by omega)
    obtain ⟨i,hi,hp⟩ := use_match he hf ha' hne hfail
    have ex {x y : ℕ} (hs : usable x y = true) (hm : ({x,y} : Finset ℕ) ∈ comb z t u v a b c)
        (hst : stops i x y = true) : False := by
      have h := hp (ord x y) (Bool.and_eq_true_iff.mp hs).1 ((ord_pair x y).symm ▸ hm)
      exact Bool.false_ne_true (h.symm.trans hst)
    rcases tL i with rfl|rfl|rfl|rfl|rfl|ht'
    · exact hn (hi.symm.trans ((er104 3).mpr rfl))
    · exact ex uv (by simp [comb]) v11
    · exact ex uu (by simp [comb]) u16
    · exact ex uz (by simp [comb]) z18
    · rcases hl with h|h
      · exact ex uv (by simp [comb]) (v19 h.2)
      · exact ex uu (by simp [comb]) (u19 h.1)
    · exact ex ut (by simp [comb]) ht'

abbrev Code := ℕ × ℕ × (ℕ × ℕ) × ℕ × ℕ × ℕ
def UV : Finset (ℕ × ℕ) := (U ×ˢ V₁) ∪ ((Icc 26 28) ×ˢ V₂)
def params : Finset Code := Zs ×ˢ T ×ˢ UV ×ˢ small ×ˢ small ×ˢ small
def pack : Code → Family
  | (z,t,(u,v),a,b,c) => comb z t u v a b c

lemma link_mem {u v : ℕ} : (u,v) ∈ UV ↔ link u v := by
  simp only [link,UV,mem_union,mem_product]

lemma link_bounds {u v : ℕ} (h : link u v) : u ∈ U ∧ v ∈ V := by
  rcases h with h|h
  · exact ⟨h.1,mem_union_left _ h.2⟩
  · exact ⟨mem_union_left _ (mem_union_right _ h.1),mem_union_right _ h.2⟩

set_option maxRecDepth 16384 in
lemma form_image {H : Family} : H ∈ params.image pack ↔ form H := by
  rw [mem_image]
  constructor
  · intro h
    obtain ⟨⟨z,t,⟨u,v⟩,a,b,c⟩,h,rfl⟩ := h
    simp only [params,mem_product,link_mem] at h
    obtain ⟨hz,ht,hl,ha,hb,hc⟩ := h
    obtain ⟨hu,hv⟩ := link_bounds hl
    exact ⟨z,hz,t,ht,u,hu,v,hv,hl,a,ha,b,hb,c,hc,rfl⟩
  · rintro ⟨z,hz,t,ht,u,_,v,_,hl,a,ha,b,hb,c,hc,rfl⟩
    refine ⟨(z,t,(u,v),a,b,c),?_,rfl⟩
    simp only [params,mem_product,link_mem]
    exact ⟨hz,ht,hl,ha,hb,hc⟩

lemma markers :
    (∀ z ∈ Zs, ∀ w ∈ Zs, ({7,z} : Finset ℕ) = {7,w} → z = w) ∧
    (∀ a ∈ small, ∀ t ∈ T, ∀ b ∈ small, ∀ w ∈ T,
      ({a,t} : Finset ℕ) = {b,w} → a = b ∧ t = w) ∧
    (∀ a ∈ small, ∀ t ∈ U, ∀ b ∈ small, ∀ w ∈ U,
      ({a,t} : Finset ℕ) = {b,w} → a = b ∧ t = w) ∧
    (∀ a ∈ small, ∀ t ∈ V, ∀ b ∈ small, ∀ w ∈ V,
      ({a,t} : Finset ℕ) = {b,w} → a = b ∧ t = w) := by decide +kernel

lemma split_order {a b c d e f g h : Finset ℕ}
    (ha : slot a = 1) (hb : slot b = 2) (hc : slot c = 3) (hd : slot d = 4)
    (he : slot e = 1) (hf : slot f = 2) (hg : slot g = 3) (hh : slot h = 4)
    (eq : ({a,b,c,d} : Family) = {e,f,g,h}) : a = e ∧ b = f ∧ c = g ∧ d = h := by
  have separated (q : Finset ℕ) (hq : q ∈ ({a,b,c,d} : Family)) :
      (slot q = 1 → q = e) ∧ (slot q = 2 → q = f) ∧
      (slot q = 3 → q = g) ∧ (slot q = 4 → q = h) := by
    rw [eq] at hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> refine ⟨?_,?_,?_,?_⟩ <;> intro hslot <;> first | rfl | omega
  exact ⟨(separated a (by simp)).1 ha,(separated b (by simp)).2.1 hb,
    (separated c (by simp)).2.2.1 hc,(separated d (by simp)).2.2.2 hd⟩

set_option maxRecDepth 16384 in
lemma pack_inj : Set.InjOn pack (params : Set Code) := by
  rintro ⟨z,t,⟨u,v⟩,a,b,c⟩ hp ⟨z',t',⟨u',v'⟩,a',b',c'⟩ hq he
  change (z,t,(u,v),a,b,c) ∈ params at hp
  change (z',t',(u',v'),a',b',c') ∈ params at hq
  simp only [params,mem_product,link_mem] at hp hq
  obtain ⟨hz,ht,hl,ha,hb,hc⟩ := hp
  obtain ⟨hz',ht',hl',ha',hb',hc'⟩ := hq
  obtain ⟨hu,hv⟩ := link_bounds hl
  obtain ⟨hu',hv'⟩ := link_bounds hl'
  obtain ⟨s1,s2,s3,s4⟩ := slots
  obtain ⟨ez,et,eu,ev⟩ := split_order
    (s1 _ hz) (s2 _ ha _ (mem_union_left _ ht)) (s3 _ hb _ hu) (s4 _ hc _ hv)
    (s1 _ hz') (s2 _ ha' _ (mem_union_left _ ht')) (s3 _ hb' _ hu') (s4 _ hc' _ hv') he
  obtain ⟨m1,m2,m3,m4⟩ := markers
  obtain rfl := m1 _ hz _ hz' ez
  obtain ⟨rfl,rfl⟩ := m2 _ ha _ ht _ ha' _ ht' et
  obtain ⟨rfl,rfl⟩ := m3 _ hb _ hu _ hb' _ hu' eu
  obtain ⟨rfl,rfl⟩ := m4 _ hc _ hv _ hc' _ hv' ev
  rfl

lemma pack_size : (params.image pack).card = 12393 := by
  rw [card_image_of_injOn pack_inj]
  simp only [params,card_product]
  decide +kernel

lemma inD : (∀ u ∈ U, u ∈ D) ∧ (∀ v ∈ V, v ∈ D) := by decide +kernel

lemma exactly {H : Family} {f : Signal} (hf : both f) :
    (active f H ∧ H.card = 4) ∧ sole f H ↔ form H := by
  constructor
  · rintro ⟨⟨ha,hn⟩,hs⟩
    exact shape hf ha hn hs
  · intro h
    obtain ⟨hn,ha,hs⟩ := recover hf h
    exact ⟨⟨ha,hn⟩,hs⟩

lemma family_size (G : Finset Family) (h : ∀ H, H ∈ G ↔ form H) : G.card = 12393 := by
  have he : G = params.image pack := Finset.ext (fun H => (h H).trans form_image.symm)
  rw [he,pack_size]

end FourTests

open FourTests
open Finset OA07Frame OF02Frame

-- The common fixed-table conversions are adapted from Of05 and Of02.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in

theorem Conjectures.TriangleLogSaving.On03 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 179
let tape : ℕ := 42882158278272245206145695092341156403660429561207476491625895752242165522945756696018230409974341125148045698009406393638226550736476580190131101500489828218457832321579624457184952244868966655812508442115022701423624696381022461508875864503891145046032156381465689105410984226832080074919877793762991364257955702837658089170667801542059078281368693350665756886136579475840568827858144963327892125530717457558699940358740963447319394162075870783531453173865867183058700480859617439203004484857304332384862856250173289290627894038271886198327515455965241369254640722433054778927249056793501678912529434897257126275120864714051280951173036307848896674391779072934640708833169722330313319783947566478200491960917987250143273300654091698266244800719436673353138056652417105181552762297150439276340588424124286322901868186797484123344508734244978809564506827561124182523689420203080442606461136135107241663772084887155142734698002155797163078899121241858540026488684478912674202109437973377873294999744232591213092998250635771134220536837083600850045340477054247132368028778240408593897507420548197462671097780432044390574636753972951273225497555862327821026229494214731074544412639619560755642884242306002035357827924661979284484675132526172077216780666093751924467746296342827118328715277085252550197267823286395833922662377131329320571461693153192336535515851615841981732921143666930476694169715444850643900032466903984185815873591932958589301680186820290563359288024837916853651472778483637823242158533629836230210786349216955789216891293231117439323911036575658746780426133636012828205375009789801117639853023427363456924021866194928130412428171421061475169102634133029256573148141675455406764196609402023581836226897683156633228287629675523974546980349776143721656594446360872291358126263335122562842222152479775553766322772435924952158204850109584797636195312471328028735849700950269049670447916687996279774939870789804354606021187869314885176479972235626838159271351914570826630017613537175060087572132283695896198026311692959578502796330144925279285225842560773030336277532383031493186952536075628445556846324345633129379558211218738018707051823868408873265066947897334102353946809567900117151740909321264407589612729029029751735262630523017869276070569281564394645714062969121649444685036539696832228735531566432045789670016328387388435171611735945423397478786288352503990235806712829889906078626681393135808675209826327596575861923355098531766892012293262474153217
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let good := fun w : ℕ → ℝ => (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let A : Finset ℕ := {76,77,79,80,81,83,85,87,88,89,90,92,93,94,95,98,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,124,125,126,127,128,130,131,132,133,134,135,137,138,139,141,142,143,144,145,147,148,149,150,151,152,153,154,155,156,157,158,160,161,163,164,165,166,167,168,169,170}
let B : Finset ℕ := {74,75,76,77,78,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,103,104,105,106,108,109,110,111,112,113,114,115,117,119,123,124,125,126,128,129,131,132,133,134,135,136,138,139,140,141,142,144,145,146,147,148,149,150,151,152,153,155,156,157,158,159,160,161,162,164,165,166,167,169}
let enc := fun U : Finset ℕ => Even (U ∩ A).card ∧ Even (U ∩ B).card
let old := I.image r
let cuts := (D.powersetCard 2).filter fun C => enc C ∧ C ∉ old
let inj := fun (p : (ℕ → ℝ) → Prop) (H : Finset (Finset ℕ)) =>
  ∀ w v, p w → p v → (∀ C ∈ H, (lin C w)^2 = (lin C v)^2) → eqD w v
let active := fun p => cuts.filter fun C => inj p (insert C old)
let fails := fun p (H : Finset (Finset ℕ)) =>
  I.filter fun e => ¬ inj p ((old.erase (r e)) ∪ H)
let link := fun u v : ℕ =>
  ((u ∈ Finset.Icc 16 19 ∨ u ∈ Finset.Icc 26 28 ∨ u ∈ Finset.Icc 38 40) ∧ v ∈ Finset.Icc 29 31) ∨
  (u ∈ Finset.Icc 26 28 ∧ (v ∈ Finset.Icc 32 34 ∨ v = 42 ∨ v ∈ Finset.Icc 59 61))
let family := (cuts.powersetCard 4).filter fun H =>
  ∃ z ∈ Finset.Icc 53 55, ∃ t ∈ Finset.Icc 56 58, ∃ u ∈ D, ∃ v ∈ D, link u v ∧
    ∃ a ∈ Finset.Icc 44 46, ∃ b ∈ Finset.Icc 44 46, ∃ c ∈ Finset.Icc 44 46,
      H = {{7,z},{a,t},{b,u},{c,v}}
let actual := fun p => ((active p).powersetCard 4).filter fun H => fails p H = {104}
actual pos = family ∧ actual good = family ∧ family.card = 12393) := by
  intro D' I' tape' r' lin' pos' good' eqD' A' B' enc' old' cuts' inj' active' fails' link' family' actual'
  have hflt : ∀ (s : Finset ℕ) (p : ℕ → Prop) (d1 d2 : DecidablePred p),
      @Finset.filter ℕ p d1 s = @Finset.filter ℕ p d2 s := fun s p d1 d2 => by
    ext x; rw [@Finset.mem_filter _ p d1, @Finset.mem_filter _ p d2]
  have hA : A' = OF02Frame.ASet := by
    ext x; simp only [A', OF02Frame.ASet, Finset.mem_insert, Finset.mem_singleton]
  have hB : B' = OF02Frame.BSet := by
    ext x; simp only [B', OF02Frame.BSet, Finset.mem_insert, Finset.mem_singleton]
  have hrow : ∀ i ∈ OA07Frame.I, r' i = OA07Frame.R i := fun i hi => by
    have h1 : r' i = OA07Frame.oldRow i := by
      dsimp only [r', OA07Frame.oldRow, D', OA07Frame.D, tape', OA07Frame.tape]
      exact hflt _ _ _ _
    exact h1.trans (OA07Frame.oldRow_eq_R (Finset.mem_range.mp hi))
  have hold : old' = OF02Frame.oldS := by
    ext U
    simp only [old', OF02Frame.oldS, I', OA07Frame.I, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, (hrow i hi).symm⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, hrow i hi⟩
  have henc : ∀ U, enc' U ↔ OF02Frame.encS U := by
    intro U
    dsimp only [enc', OF02Frame.encS]
    exact and_congr
      (iff_of_eq (congrArg Even (congrArg Finset.card (by ext x; simp only [@Finset.mem_inter, hA]))))
      (iff_of_eq (congrArg Even (congrArg Finset.card (by ext x; simp only [@Finset.mem_inter, hB]))))
  have hcuts : cuts' = OF02Frame.cutsS := by
    ext C
    dsimp only [cuts', OF02Frame.cutsS]
    rw [@Finset.mem_filter, @Finset.mem_filter]
    refine and_congr Iff.rfl (and_congr (henc C) (by rw [hold]))
  have hlin : ∀ U w, lin' U w = OF02Frame.linS U w := by
    intro U w
    dsimp only [lin', OF02Frame.linS, D', OA07Frame.D]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ U <;> simp [hx]
  have hgood_eq : ∀ w, good' w ↔ OF02Frame.goodS w := by
    intro w
    dsimp only [good', OF02Frame.goodS, D', OA07Frame.D, OF02Frame.live]
    rw [hflt (Finset.range 171) (fun x => 0 < w x) _ (Classical.decPred _)]

  have hinj : ∀ p H, inj' p H ↔ injS p H := by
    intro p H
    constructor
    · intro h w v hw hv hsq
      exact h w v hw hv fun C hC => by rw [hlin,hlin]; exact hsq C hC
    · intro h w v hw hv hsq
      exact h w v hw hv fun C hC => by rw [← hlin,← hlin]; exact hsq C hC
  have hi : ∀ (C : Finset ℕ) (L : Family),
      (@insert _ _ (@Finset.instInsert _ fun a b => Classical.propDecidable (a = b))
        C L) = insert C L := by
    intro C L
    ext Y
    rw [@Finset.mem_insert _ (fun a b => Classical.propDecidable (a = b)), Finset.mem_insert]
  have hp : ∀ a b : ℕ,
      (@insert _ _ (@Finset.instInsert _ fun x y => Classical.propDecidable (x = y))
        a {b}) = ({a,b} : Finset ℕ) := by
    intro a b
    ext Y
    rw [@Finset.mem_insert _ (fun x y => Classical.propDecidable (x = y)), Finset.mem_insert]
  have hact : ∀ f H, H ⊆ active' f ↔ active f H := by
    intro f H
    have hm : ∀ C, C ∈ active' f ↔ C ∈ cutsS ∧ injS f (insert C oldS) := by
      intro C
      dsimp only [active']
      rw [@Finset.mem_filter,hcuts,hinj,hi,hold]
    exact ⟨fun h C hc => (hm C).mp (h hc), fun h C hc => (hm C).mpr (h C hc)⟩
  have hfail : ∀ f H e, e ∈ fails' f H ↔ e ∈ I ∧ ¬ test f H e := by
    intro f H e
    dsimp only [fails',test]
    rw [@Finset.mem_filter]
    refine and_congr_right fun he => ?_
    rw [hinj]
    apply not_congr
    apply iff_of_eq
    apply congrArg (injS f)
    ext Y
    rw [@Finset.mem_union,@Finset.mem_union,@Finset.mem_erase,@Finset.mem_erase,hold,hrow e he]
  have hs : ∀ f H, fails' f H = {104} ↔ sole f H := by
    intro f H
    constructor
    · intro heq
      have hh : 104 ∈ fails' f H := heq.symm ▸ mem_singleton_self _
      refine ⟨((hfail _ _ _).mp hh).2,?_⟩
      intro e he hn
      by_contra h
      have hem := (hfail f H e).mpr ⟨he,h⟩
      rw [heq,mem_singleton] at hem
      exact hn hem
    · intro hh
      ext e
      rw [hfail,mem_singleton]
      constructor
      · intro h
        by_contra hn
        exact h.2 (hh.2 _ h.1 hn)
      · rintro rfl
        exact ⟨by decide,hh.1⟩
  have hl : ∀ u v, link' u v ↔ link u v := by
    intro u v
    simp only [link',link,U,V₁,V₂,mem_union,mem_singleton,or_assoc]
  have fam : ∀ H, H ∈ family' ↔ form H := by
    intro H
    dsimp only [family']
    rw [@Finset.mem_filter,hcuts,mem_powersetCard]
    simp only [hp,hi,hl]
    constructor
    · rintro ⟨_,z,hz,t,ht,u,_,v,_,hl',a,ha,b,hb,c,hc,heq⟩
      obtain ⟨hu,hv⟩ := link_bounds hl'
      exact ⟨z,hz,t,ht,u,hu,v,hv,hl',a,ha,b,hb,c,hc,heq⟩
    · intro h
      obtain ⟨hn,ha,_⟩ := recover dense_pos h
      refine ⟨⟨fun C hC => (ha C hC).1,hn⟩,?_⟩
      obtain ⟨z,hz,t,ht,u,hu,v,hv,hlink,a,hA,b,hB,c,hC,heq⟩ := h
      exact ⟨z,hz,t,ht,u,inD.1 _ hu,v,inD.2 _ hv,hlink,a,hA,b,hB,c,hC,heq⟩
  have result : ∀ f, both f → actual' f = family' := by
    intro f hf
    ext H
    rw [fam]
    dsimp only [actual']
    rw [@Finset.mem_filter,mem_powersetCard,hact,hs]
    exact exactly hf
  have he : good' = goodS := funext fun w => propext (hgood_eq w)
  rw [he]
  exact ⟨result pos' dense_pos,result goodS dense_good,family_size _ fam⟩
