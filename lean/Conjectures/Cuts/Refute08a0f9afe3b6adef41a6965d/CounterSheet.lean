import Mathlib
import Conjectures.Bsd.ClosureLowerWaveCV1
import Conjectures.Cuts.Refute08a0f9afe3b6adef41a6965d.CatLengthBuild
import Conjectures.Cuts.Refute08a0f9afe3b6adef41a6965d.UPTensorHelper

/-!
Concrete finite-dimensional KB-vector-space Sheet with half-integer length,
KB-linearity, and strictly associative Kronecker tensor product.
-/

noncomputable section

namespace Conjectures.Cuts.WordGridCounter

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

abbrev Ob0 : Type 1 := ULift.{1} ℕ
abbrev El0 : Type 1 := ULift.{1} (DFinsupp (fun n : ℕ => Fin n → KB))


private def mkEl (n : ℕ) (v : Fin n → KB) : El0 :=
  ULift.up (DFinsupp.single n v)

private def smulEl (a : KB) (x : El0) : El0 :=
  ULift.up (a • x.down)

private lemma mkEl_apply_same (n : ℕ) (v : Fin n → KB) :
    (mkEl n v).down n = v :=
  DFinsupp.single_eq_same

private lemma mkEl_apply_ne {n m : ℕ} (h : m ≠ n) (v : Fin n → KB) :
    (mkEl n v).down m = 0 :=
  DFinsupp.single_eq_of_ne h

private lemma mkEl_smul (a : KB) (n : ℕ) (v : Fin n → KB) :
    mkEl n (a • v) = smulEl a (mkEl n v) := by
  apply ULift.ext; apply DFinsupp.ext; intro m
  by_cases h : m = n
  · subst h; simp [mkEl, smulEl]
  · change (mkEl n (a • v)).down m = a • (mkEl n v).down m
    rw [mkEl_apply_ne h, mkEl_apply_ne h, smul_zero]

private lemma mkEl_add (n : ℕ) (u v : Fin n → KB) :
    mkEl n (u + v) = mkEl n u + mkEl n v := by
  apply ULift.ext; apply DFinsupp.ext; intro m
  by_cases h : m = n
  · subst h; change (mkEl m (u + v)).down m = (mkEl m u).down m + (mkEl m v).down m; simp [mkEl_apply_same]
  · change (mkEl n (u + v)).down m = (mkEl n u).down m + (mkEl n v).down m; rw [mkEl_apply_ne h, mkEl_apply_ne h, mkEl_apply_ne h, add_zero]

private lemma smulEl_add (a : KB) (x y : El0) :
    smulEl a (x + y) = smulEl a x + smulEl a y := by
  apply ULift.ext; exact smul_add a x.down y.down

private lemma smulEl_zero (a : KB) : smulEl a 0 = 0 := by
  apply ULift.ext; exact smul_zero a

private lemma smulEl_one (x : El0) : smulEl 1 x = x := by
  apply ULift.ext; exact one_smul KB x.down

private lemma smulEl_mul (a b : KB) (x : El0) :
    smulEl (a * b) x = smulEl a (smulEl b x) := by
  apply ULift.ext; exact mul_smul a b x.down

private lemma add_smulEl (a b : KB) (x : El0) :
    smulEl (a + b) x = smulEl a x + smulEl b x := by
  apply ULift.ext; exact add_smul a b x.down

private def pr0 (X : Ob0) : El0 →+ El0 where
  toFun x := mkEl X.down (x.down X.down)
  map_zero' := by apply ULift.ext; simp [mkEl]
  map_add' x y := by apply ULift.ext; simp [mkEl, DFinsupp.single_add]

private def fiber0 (X : Ob0) : AddSubgroup El0 :=
  { carrier := { x | ∀ m, m ≠ X.down → x.down m = 0 }
    zero_mem' := fun _ _ => rfl, add_mem' := fun {x y} hx hy m hm => by
      change x.down m + y.down m = 0
      rw [hx m hm, hy m hm, add_zero]
    neg_mem' := fun {x} hx m hm => by
      change -x.down m = 0
      rw [hx m hm, neg_zero] }

private lemma pr0_mem (X : Ob0) (x : El0) : pr0 X x ∈ fiber0 X := by
  intro m hm
  exact DFinsupp.single_eq_of_ne hm

private lemma pr0_self (X : Ob0) {x : El0} (hx : x ∈ fiber0 X) : pr0 X x = x := by
  apply ULift.ext
  apply DFinsupp.ext; intro m
  by_cases h : m = X.down
  · subst h; simp [pr0, mkEl]
  · change (DFinsupp.single (β := fun k => Fin k → KB) X.down (x.down X.down)) m = x.down m; rw [DFinsupp.single_eq_of_ne h, hx m h]

private lemma pr0_ne {X Y : Ob0} {x : El0} (hne : X ≠ Y) (hx : x ∈ fiber0 Y) :
    pr0 X x = 0 := by
  apply ULift.ext
  have h1 : X.down ≠ Y.down := fun h => hne (ULift.ext h)
  simp [pr0, mkEl, hx X.down h1]

private lemma pr0_smul (X : Ob0) (a : KB) (x : El0) :
    pr0 X (smulEl a x) = smulEl a (pr0 X x) := by
  apply ULift.ext
  apply DFinsupp.ext; intro m
  by_cases h : m = X.down
  · subst h; simp [pr0, mkEl, smulEl]
  · change (mkEl X.down (a • x.down X.down)).down m = a • (mkEl X.down (x.down X.down)).down m; rw [mkEl_apply_ne h, mkEl_apply_ne h, smul_zero]

private def adm0 (U : AddSubgroup El0) : Prop :=
  (∃ s : Finset ℕ, ∀ x ∈ U, ∀ n, n ∉ s → x.down n = 0) ∧
  (∀ X : Ob0, ∀ x ∈ U, pr0 X x ∈ U) ∧
  (∀ a : KB, ∀ x ∈ U, smulEl a x ∈ U)

private def arrows0 (X Y : Ob0) : AddSubgroup (El0 →+ El0) :=
  { carrier := { f | (∀ x, f (pr0 X x) = f x) ∧ (∀ x, f x ∈ fiber0 Y) ∧
                     (∀ a : KB, ∀ x, f (smulEl a x) = smulEl a (f x)) }
    zero_mem' := ⟨fun _ => rfl, fun _ _ _ => rfl, fun a _ => (smulEl_zero a).symm⟩, add_mem' := fun {f g} hf hg =>
      ⟨fun x => by simp [hf.1 x, hg.1 x],
       fun x => (fiber0 Y).add_mem (hf.2.1 x) (hg.2.1 x),
       fun a x => by simp [hf.2.2 a x, hg.2.2 a x, smulEl_add]⟩
    neg_mem' := fun {f} hf =>
      ⟨fun x => by simp [hf.1 x],
       fun x => (fiber0 Y).neg_mem (hf.2.1 x),
       fun a x => by
         change -f (smulEl a x) = smulEl a (-f x)
         rw [hf.2.2 a x]; apply ULift.ext; exact (smul_neg a _).symm⟩ }

private def inlVec (m n : ℕ) (v : Fin m → KB) : Fin (m + n) → KB :=
  fun i => if h : i.val < m then v ⟨i.val, h⟩ else 0

private def inrVec (m n : ℕ) (v : Fin n → KB) : Fin (m + n) → KB :=
  fun i => if h : m ≤ i.val then v ⟨i.val - m, by omega⟩ else 0

private def fstVec (m n : ℕ) (v : Fin (m + n) → KB) : Fin m → KB :=
  fun i => v ⟨i.val, by omega⟩

private def sndVec (m n : ℕ) (v : Fin (m + n) → KB) : Fin n → KB :=
  fun i => v ⟨m + i.val, by omega⟩

private def mkArrFun (m n : ℕ) (φ : (Fin m → KB) →ₗ[KB] (Fin n → KB)) : El0 →+ El0 where
  toFun x := mkEl n (φ (x.down m))
  map_zero' := by apply ULift.ext; simp [mkEl]
  map_add' x y := by apply ULift.ext; simp [mkEl, map_add, DFinsupp.single_add]

private lemma mkArrFun_mem (m n : ℕ) (φ : (Fin m → KB) →ₗ[KB] (Fin n → KB)) :
    mkArrFun m n φ ∈ arrows0 (ULift.up m) (ULift.up n) := by
  refine ⟨fun x => ?_, fun x k hk => DFinsupp.single_eq_of_ne hk, fun a x => ?_⟩
  · apply ULift.ext; simp [mkArrFun, pr0, mkEl]
  · change mkEl n (φ (a • x.down m)) = smulEl a (mkEl n (φ (x.down m))); rw [map_smul, mkEl_smul]

private def inlLin (m n : ℕ) : (Fin m → KB) →ₗ[KB] (Fin (m + n) → KB) where
  toFun := inlVec m n
  map_add' x y := by ext i; unfold inlVec; by_cases h : i.val < m <;> simp [h]
  map_smul' a x := by ext i; unfold inlVec; by_cases h : i.val < m <;> simp [h]

private def inrLin (m n : ℕ) : (Fin n → KB) →ₗ[KB] (Fin (m + n) → KB) where
  toFun := inrVec m n
  map_add' x y := by ext i; unfold inrVec; by_cases h : m ≤ i.val <;> simp [h]
  map_smul' a x := by ext i; unfold inrVec; by_cases h : m ≤ i.val <;> simp [h]

private def fstLin (m n : ℕ) : (Fin (m + n) → KB) →ₗ[KB] (Fin m → KB) where
  toFun := fstVec m n
  map_add' x y := by ext i; rfl
  map_smul' a x := by ext i; rfl

private def sndLin (m n : ℕ) : (Fin (m + n) → KB) →ₗ[KB] (Fin n → KB) where
  toFun := sndVec m n
  map_add' x y := by ext i; rfl
  map_smul' a x := by ext i; rfl

private def inl0 (X Y : Ob0) : El0 →+ El0 := mkArrFun X.down (X.down + Y.down) (inlLin X.down Y.down)
private def inr0 (X Y : Ob0) : El0 →+ El0 := mkArrFun Y.down (X.down + Y.down) (inrLin X.down Y.down)
private def fst0 (X Y : Ob0) : El0 →+ El0 := mkArrFun (X.down + Y.down) X.down (fstLin X.down Y.down)
private def snd0 (X Y : Ob0) : El0 →+ El0 := mkArrFun (X.down + Y.down) Y.down (sndLin X.down Y.down)

abbrev N : Sheet where
  Ob := Ob0
  El := El0
  grp := inferInstance
  adm := adm0
  fiber := fiber0
  pr := pr0
  arrows := arrows0
  zero := ULift.up 0
  plus X Y := ULift.up (X.down + Y.down)
  fst := fst0
  snd := snd0
  inl := inl0
  inr := inr0
  adm_bot :=
    ⟨⟨∅, fun x hx n _ => by rw [AddSubgroup.mem_bot.mp hx]; rfl⟩,
     fun X x hx => by rw [AddSubgroup.mem_bot.mp hx, map_zero]; exact zero_mem _,
     fun a x hx => by rw [AddSubgroup.mem_bot.mp hx, smulEl_zero]; exact zero_mem _⟩
  adm_inf hu hv :=
    ⟨let ⟨s, hs⟩ := hu.1; ⟨s, fun x hx => hs x hx.1⟩,
     fun X x hx => ⟨hu.2.1 X x hx.1, hv.2.1 X x hx.2⟩,
     fun a x hx => ⟨hu.2.2 a x hx.1, hv.2.2 a x hx.2⟩⟩
  adm_sup {U V} hu hv := by
    classical
    obtain ⟨s1, hs1⟩ := hu.1
    obtain ⟨s2, hs2⟩ := hv.1
    refine ⟨⟨s1 ∪ s2, fun x hx n hn => ?_⟩, fun X x hx => ?_, fun a x hx => ?_⟩
    · obtain ⟨u, hu', v, hv', rfl⟩ := AddSubgroup.mem_sup.mp hx
      simp only [Finset.mem_union, not_or] at hn
      change u.down n + v.down n = 0
      rw [hs1 u hu' n hn.1, hs2 v hv' n hn.2, add_zero]
    · obtain ⟨u, hu', v, hv', rfl⟩ := AddSubgroup.mem_sup.mp hx
      rw [map_add]
      exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hu.2.1 X u hu'))
        (AddSubgroup.mem_sup_right (hv.2.1 X v hv'))
    · obtain ⟨u, hu', v, hv', rfl⟩ := AddSubgroup.mem_sup.mp hx
      rw [smulEl_add]
      exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hu.2.2 a u hu'))
        (AddSubgroup.mem_sup_right (hv.2.2 a v hv'))
  adm_fiber X :=
    ⟨⟨{X.down}, fun x hx n hn => hx n (by simpa using hn)⟩,
     fun Y x hx => by
       by_cases h : Y = X
       · subst h; rw [pr0_self Y hx]; exact hx
       · rw [pr0_ne h hx]; exact zero_mem _,
     fun a x hx n hn => by
       change a • x.down n = 0
       rw [hx n hn, smul_zero]⟩
  pr_mem := pr0_mem
  pr_self := pr0_self
  pr_ne := pr0_ne
  adm_closed hu := hu.2.1
  adm_finite {U} hu := by
    classical
    obtain ⟨s, hs⟩ := hu.1
    refine ⟨s.image ULift.up, fun x hx => ?_⟩
    apply ULift.ext
    apply DFinsupp.ext; intro n
    have hsum : (∑ X ∈ s.image ULift.up, pr0 X x).down =
        ∑ X ∈ s.image ULift.up, (pr0 X x).down := by
      induction (s.image ULift.up) using Finset.induction_on with
      | empty => rfl
      | insert a t hat ih =>
        rw [Finset.sum_insert hat, Finset.sum_insert hat]
        exact congrArg ((pr0 a x).down + ·) ih
    rw [hsum, show (∑ X ∈ s.image ULift.up, (pr0 X x).down) n = ∑ X ∈ s.image ULift.up, (pr0 X x).down n from map_sum (DFinsupp.evalAddMonoidHom n) _ _, Finset.sum_image (fun _ _ _ _ h => congrArg ULift.down h)]
    by_cases hn : n ∈ s
    · rw [Finset.sum_eq_single n]
      · simp [pr0, mkEl]
      · intro b _ hbn; exact DFinsupp.single_eq_of_ne (Ne.symm hbn)
      · intro h; exact absurd hn h
    · rw [hs x hx n hn]
      apply Finset.sum_eq_zero
      intro b hb
      have hbn : b ≠ n := fun h => hn (h ▸ hb)
      exact DFinsupp.single_eq_of_ne (Ne.symm hbn)
  src_rule hf := hf.1
  tgt_rule hf := hf.2.1
  adm_map {X Y f U} hf hu :=
    ⟨⟨{Y.down}, fun y hy n hn => by
       obtain ⟨x, _, rfl⟩ := hy
       exact hf.2.1 x n (by simpa using hn)⟩,
     fun Z y hy => by
       obtain ⟨x, hx, rfl⟩ := hy
       by_cases h : Z = Y
       · subst h; rw [pr0_self Z (hf.2.1 x)]; exact ⟨x, hx, rfl⟩
       · rw [pr0_ne h (hf.2.1 x)]; exact zero_mem _,
     fun a y hy => by
       obtain ⟨x, hx, rfl⟩ := hy
       exact ⟨smulEl a x, hu.2.2 a x hx, hf.2.2 a x⟩⟩
  adm_comap {X Y f V} hf hv :=
    ⟨⟨{X.down}, fun x hx n hn => hx.1 n (by simpa using hn)⟩,
     fun Z x hx => by
       by_cases h : Z = X
       · subst h; rw [pr0_self Z hx.1]; exact hx
       · rw [pr0_ne h hx.1]; exact zero_mem _,
     fun a x hx => by
       refine ⟨fun n hn => ?_, ?_⟩
       · change a • x.down n = 0; rw [hx.1 n hn, smul_zero]
       · change f (smulEl a x) ∈ V; rw [hf.2.2 a x]; exact hv.2.2 a (f x) hx.2⟩
  id_rule X :=
    ⟨fun x => pr0_self X (pr0_mem X x),
     fun x => pr0_mem X x,
     fun a x => pr0_smul X a x⟩
  comp_rule := fun {X Y Z f g} hf hg =>
    ⟨fun x => by simp [hf.1 x],
     fun x => hg.2.1 (f x),
     fun a x => by simp [hf.2.2 a x, hg.2.2 a (f x)]⟩
  fiber_zero := by
    apply le_antisymm _ bot_le
    intro x hx
    rw [AddSubgroup.mem_bot]
    apply ULift.ext
    apply DFinsupp.ext; intro n
    by_cases h : n = 0
    · subst h; ext i; exact Fin.elim0 i
    · exact hx n h
  fst_rule X Y := mkArrFun_mem (X.down + Y.down) X.down (fstLin X.down Y.down)
  snd_rule X Y := mkArrFun_mem (X.down + Y.down) Y.down (sndLin X.down Y.down)
  inl_rule X Y := mkArrFun_mem X.down (X.down + Y.down) (inlLin X.down Y.down)
  inr_rule X Y := mkArrFun_mem Y.down (X.down + Y.down) (inrLin X.down Y.down)
  fst_pair X Y x y := by
    change mkEl X.down (fstVec X.down Y.down ((mkEl (X.down + Y.down) (inlVec X.down Y.down (x.down X.down)) +
      mkEl (X.down + Y.down) (inrVec X.down Y.down (y.down Y.down))).down (X.down + Y.down))) =
      mkEl X.down (x.down X.down)
    rw [← mkEl_add, mkEl_apply_same]
    congr 1; ext i
    simp [fstVec, inlVec, inrVec, show ¬ (X.down ≤ i.val) by omega]
  snd_pair X Y x y := by
    change mkEl Y.down (sndVec X.down Y.down ((mkEl (X.down + Y.down) (inlVec X.down Y.down (x.down X.down)) +
      mkEl (X.down + Y.down) (inrVec X.down Y.down (y.down Y.down))).down (X.down + Y.down))) =
      mkEl Y.down (y.down Y.down)
    rw [← mkEl_add, mkEl_apply_same]
    congr 1; ext i
    simp [sndVec, inlVec, inrVec, show ¬ (X.down + i.val < X.down) by omega]
  pair_fst_snd X Y z := by
    change mkEl (X.down + Y.down) (inlVec X.down Y.down ((mkEl X.down (fstVec X.down Y.down (z.down (X.down + Y.down)))).down X.down)) +
      mkEl (X.down + Y.down) (inrVec X.down Y.down ((mkEl Y.down (sndVec X.down Y.down (z.down (X.down + Y.down)))).down Y.down)) =
      mkEl (X.down + Y.down) (z.down (X.down + Y.down))
    rw [← mkEl_add, mkEl_apply_same, mkEl_apply_same]
    congr 1; ext i
    simp only [Pi.add_apply, inlVec, inrVec, fstVec, sndVec]
    by_cases h : i.val < X.down
    · have h2 : ¬ X.down ≤ i.val := by omega
      simp [h, h2]
    · have h2 : X.down ≤ i.val := by omega
      simp only [h, ↓reduceDIte, h2, zero_add]
      exact congrArg (z.down (X.down + Y.down)) (Fin.ext (by dsimp; omega))
  graph_rule X Y f hsrc htgt hadm := by
    refine ⟨hsrc, htgt, fun a x => ?_⟩
    have hmem : (inl0 X Y + (inr0 X Y).comp f) (pr0 X x) ∈
        (fiber0 X).map (inl0 X Y + (inr0 X Y).comp f) :=
      ⟨pr0 X x, pr0_mem X x, rfl⟩
    obtain ⟨z, hz, heq⟩ := hadm.2.2 a _ hmem
    have hlin_inl : ∀ u, inl0 X Y (smulEl a u) = smulEl a (inl0 X Y u) :=
      (mkArrFun_mem X.down (X.down + Y.down) (inlLin X.down Y.down)).2.2 a
    have hlin_inr : ∀ u, inr0 X Y (smulEl a u) = smulEl a (inr0 X Y u) :=
      (mkArrFun_mem Y.down (X.down + Y.down) (inrLin X.down Y.down)).2.2 a
    have hlin_fst : ∀ u, fst0 X Y (smulEl a u) = smulEl a (fst0 X Y u) :=
      (mkArrFun_mem (X.down + Y.down) X.down (fstLin X.down Y.down)).2.2 a
    have hlin_snd : ∀ u, snd0 X Y (smulEl a u) = smulEl a (snd0 X Y u) :=
      (mkArrFun_mem (X.down + Y.down) Y.down (sndLin X.down Y.down)).2.2 a
    have hfst : z = smulEl a (pr0 X x) := by
      have h1 := congrArg (fst0 X Y) heq
      simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply] at h1
      rw [hlin_fst] at h1
      have hfp : ∀ u v, fst0 X Y (inl0 X Y u + inr0 X Y v) = pr0 X u := fun u v => by
        change mkEl X.down (fstVec X.down Y.down ((mkEl (X.down + Y.down) (inlVec X.down Y.down (u.down X.down)) +
          mkEl (X.down + Y.down) (inrVec X.down Y.down (v.down Y.down))).down (X.down + Y.down))) = mkEl X.down (u.down X.down)
        rw [← mkEl_add, mkEl_apply_same]; congr 1; ext i
        simp [fstVec, inlVec, inrVec, show ¬ (X.down ≤ i.val) by omega]
      have hfp1 := hfp z (f z)
      have hfp2 := hfp (pr0 X x) (f (pr0 X x))
      rw [hfp1, hfp2, pr0_self X hz, pr0_self X (pr0_mem X x)] at h1
      exact h1
    have hsnd : f z = smulEl a (f (pr0 X x)) := by
      have h2 := congrArg (snd0 X Y) heq
      simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply] at h2
      rw [hlin_snd] at h2
      have hsp : ∀ u v, snd0 X Y (inl0 X Y u + inr0 X Y v) = pr0 Y v := fun u v => by
        change mkEl Y.down (sndVec X.down Y.down ((mkEl (X.down + Y.down) (inlVec X.down Y.down (u.down X.down)) +
          mkEl (X.down + Y.down) (inrVec X.down Y.down (v.down Y.down))).down (X.down + Y.down))) = mkEl Y.down (v.down Y.down)
        rw [← mkEl_add, mkEl_apply_same]; congr 1; ext i
        simp [sndVec, inlVec, inrVec, show ¬ (X.down + i.val < X.down) by omega]
      have hsp1 := hsp z (f z)
      have hsp2 := hsp (pr0 X x) (f (pr0 X x))
      rw [hsp1, hsp2, pr0_self Y (htgt z), pr0_self Y (htgt (pr0 X x))] at h2
      exact h2
    calc f (smulEl a x)
        = f (pr0 X (smulEl a x)) := (hsrc _).symm
      _ = f (smulEl a (pr0 X x)) := by rw [pr0_smul]
      _ = f z := by rw [hfst]
      _ = smulEl a (f (pr0 X x)) := hsnd
      _ = smulEl a (f x) := by rw [hsrc x]

/-! ## Length on N: half of KB-dimension -/

private def slice (U : N.Cut) (n : ℕ) : Submodule KB (Fin n → KB) :=
  { carrier := { v | mkEl n v ∈ U.sg }
    zero_mem' := by
      change mkEl n 0 ∈ U.sg
      have : mkEl n 0 = 0 := by apply ULift.ext; simp [mkEl]
      rw [this]; exact U.sg.zero_mem, add_mem' := fun {u v} hx hy => by
      change mkEl n (u + v) ∈ U.sg
      rw [mkEl_add]; exact U.sg.add_mem hx hy
    smul_mem' := fun a v hv => by
      change mkEl n (a • v) ∈ U.sg
      have : mkEl n (a • v) = smulEl a (mkEl n v) := mkEl_smul a n v
      rw [this]; exact U.adm.2.2 a _ hv }

private lemma slice_inf (U V : N.Cut) (n : ℕ) :
    slice (U ⊓ V) n = slice U n ⊓ slice V n := by
  ext v; rfl

private lemma slice_sup (U V : N.Cut) (n : ℕ) :
    slice (U ⊔ V) n = slice U n ⊔ slice V n := by
  ext v
  simp only [slice, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
    Submodule.mem_sup]
  constructor
  · intro hv
    obtain ⟨u, hu, w, hw, heq⟩ := AddSubgroup.mem_sup.mp hv
    refine ⟨u.down n, U.adm.2.1 (ULift.up n) u hu, w.down n, V.adm.2.1 (ULift.up n) w hw, ?_⟩
    have h1 := congrArg (fun z : El0 => z.down n) heq
    simpa [mkEl] using h1
  · rintro ⟨u, hu, w, hw, rfl⟩
    have : mkEl n (u + w) = mkEl n u + mkEl n w := by
      apply ULift.ext; simp [mkEl, DFinsupp.single_add]
    rw [this]
    exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left hu) (AddSubgroup.mem_sup_right hw)

private def arrLin (f : N.Arr) : (Fin f.src.down → KB) →ₗ[KB] (Fin f.tgt.down → KB) where
  toFun v := (f (mkEl f.src.down v)).down f.tgt.down
  map_add' x y := by
    have h1 : f.run (mkEl f.src.down (x + y)) = f.run (mkEl f.src.down x) + f.run (mkEl f.src.down y) := by
      rw [mkEl_add]; exact f.run.map_add _ _
    exact congrArg (fun z : El0 => z.down f.tgt.down) h1
  map_smul' a x := by
    have h1 : f.run (mkEl f.src.down (a • x)) = smulEl a (f.run (mkEl f.src.down x)) := by
      rw [mkEl_smul]; exact f.good.2.2 a _
    exact congrArg (fun z : El0 => z.down f.tgt.down) h1

private lemma slice_map (f : N.Arr) {U : N.Cut} (hu : U ≤ f.src.full) :
    slice (f.map U) f.tgt.down = Submodule.map (arrLin f) (slice U f.src.down) := by
  ext w
  simp only [slice, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
    Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, heq⟩
    refine ⟨x.down f.src.down, U.adm.2.1 f.src x hx, ?_⟩
    have h1 : f (pr0 f.src x) = f x := f.good.1 x
    have h2 := congrArg (fun z : El0 => z.down f.tgt.down) (h1.trans heq)
    simpa [arrLin, pr0, mkEl] using h2
  · rintro ⟨v, hv, rfl⟩
    refine ⟨mkEl f.src.down v, hv, ?_⟩
    exact (pr0_self f.tgt (f.good.2.1 (mkEl f.src.down v))).symm

private lemma slice_inf_ker (f : N.Arr) {U : N.Cut} (hu : U ≤ f.src.full) :
    slice (U ⊓ f.ker) f.src.down = slice U f.src.down ⊓ LinearMap.ker (arrLin f) := by
  ext v
  simp only [slice, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
    Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · rintro ⟨hv, hker⟩
    refine ⟨hv, ?_⟩
    have h0 : f.run (mkEl f.src.down v) = 0 := AddSubgroup.mem_bot.mp hker.2
    change (f.run (mkEl f.src.down v)).down f.tgt.down = 0
    rw [h0]; rfl
  · rintro ⟨hv, h0⟩
    refine ⟨hv, fun m hm => mkEl_apply_ne hm v, ?_⟩
    change f (mkEl f.src.down v) = 0
    rw [(pr0_self f.tgt (f.good.2.1 (mkEl f.src.down v))).symm]
    change mkEl f.tgt.down (arrLin f v) = 0
    rw [h0]; apply ULift.ext; exact DFinsupp.single_zero f.tgt.down

private def halfEval (X : N.Ob) (U : N.Cut) : ℝ :=
  (1 / 2 : ℝ) * (Module.finrank KB ↥(slice U X.down) : ℝ)

private def chargeN : N.Charge :=
  Charge.ofFiber halfEval
    (fun X U V _ _ => by
      simp only [halfEval]
      rw [slice_inf, slice_sup]
      have h := Submodule.finrank_sup_add_finrank_inf_eq (slice U X.down) (slice V X.down)
      have hR : ((Module.finrank KB ↥(slice U X.down ⊔ slice V X.down) : ℕ) : ℝ) +
          ((Module.finrank KB ↥(slice U X.down ⊓ slice V X.down) : ℕ) : ℝ) =
          (Module.finrank KB ↥(slice U X.down) : ℝ) + (Module.finrank KB ↥(slice V X.down) : ℝ) := by
        exact_mod_cast h
      linarith)
    (fun f U hu => by
      simp only [halfEval]
      rw [slice_map f hu, slice_inf_ker f hu]
      let g := (arrLin f).domRestrict (slice U f.src.down)
      have hrg : LinearMap.range g = Submodule.map (arrLin f) (slice U f.src.down) := by
        ext w; simp [g, Submodule.mem_map]
      have hker : Module.finrank KB (LinearMap.ker g) =
          Module.finrank KB ↥(slice U f.src.down ⊓ LinearMap.ker (arrLin f)) := by
        let e : LinearMap.ker g ≃ₗ[KB] ↥(slice U f.src.down ⊓ LinearMap.ker (arrLin f)) :=
          { toFun := fun ⟨⟨v, hv⟩, hk⟩ => ⟨v, hv, hk⟩
            invFun := fun ⟨v, hv, hk⟩ => ⟨⟨v, hv⟩, hk⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact e.finrank_eq
      have hrn := LinearMap.finrank_range_add_finrank_ker g
      rw [hrg, hker] at hrn
      have hR : (Module.finrank KB ↥(Submodule.map (arrLin f) (slice U f.src.down)) : ℝ) +
          (Module.finrank KB ↥(slice U f.src.down ⊓ LinearMap.ker (arrLin f)) : ℝ) =
          (Module.finrank KB ↥(slice U f.src.down) : ℝ) := by
        exact_mod_cast hrn
      linarith)

instance instLengthN : N.Length :=
  chargeN.toLength (chargeN.mono_of_fiber fun X U V huv hv => by
    unfold chargeN; rw [Charge.ofFiber_eval (huv.trans hv), Charge.ofFiber_eval hv]
    simp only [halfEval]
    have hle : slice U X.down ≤ slice V X.down := fun v hv => huv hv
    have hfr : Module.finrank KB (slice U X.down) ≤ Module.finrank KB (slice V X.down) :=
      Submodule.finrank_mono hle
    have hR : (Module.finrank KB (slice U X.down) : ℝ) ≤ Module.finrank KB (slice V X.down) := by
      exact_mod_cast hfr
    linarith)

theorem rk_N (X : N.Ob) : X.rk = (X.down : ℝ) / 2 := by
  change chargeN.eval X.full = (X.down : ℝ) / 2
  unfold chargeN; rw [Charge.ofFiber_eval le_rfl]
  simp only [halfEval]
  have htop : slice X.full X.down = ⊤ := by
    ext v
    simp only [slice, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, Submodule.mem_top, iff_true]
    exact fun m hm => mkEl_apply_ne hm v
  rw [htop, finrank_top, Module.finrank_fin_fun]
  ring

/-! ## Linear KB on N -/

private def scaArr (a : KB) (X : N.Ob) : N.Arr where
  src := X
  tgt := X
  run :=
    { toFun := fun x => smulEl a (pr0 X x)
      map_zero' := by simp [smulEl_zero]
      map_add' := fun x y => by rw [map_add, smulEl_add] }
  good :=
    ⟨fun x => by simp [pr0_self X (pr0_mem X x)],
     fun x m hm => by
       change a • (pr0 X x).down m = 0
       rw [pr0_mem X x m hm, smul_zero],
     fun b x => by
       change smulEl a (pr0 X (smulEl b x)) = smulEl b (smulEl a (pr0 X x))
       rw [pr0_smul, ← smulEl_mul, ← smulEl_mul, mul_comm]⟩

instance instLinearN : N.Linear KB where
  scalar a :=
    { app := scaArr a
      on := fun _ => ⟨rfl, rfl⟩
      natural := fun f => Arr.ext rfl rfl fun x => by
        change f (smulEl a (pr0 f.src x)) = smulEl a (pr0 f.tgt (f x))
        rw [f.good.2.2 a, f.good.1 x, pr0_self f.tgt (f.good.2.1 x)]
      stable := fun X U hU => by
        rintro _ ⟨x, hx, rfl⟩
        change smulEl a (pr0 X x) ∈ U.sg
        exact U.adm.2.2 a _ (U.adm.2.1 X x hx) }
  add X a b := Arr.ext rfl rfl fun x => by
    rw [Arr.add_apply (f := scaArr a X) (g := scaArr b X) ⟨rfl, rfl⟩]
    exact add_smulEl a b (pr0 X x)
  mul X a b := Arr.ext rfl rfl fun x => by
    rw [Arr.comp_apply]
    change smulEl (a * b) (pr0 X x) = smulEl a (pr0 X (smulEl b (pr0 X x)))
    rw [pr0_smul, pr0_self X (pr0_mem X x), smulEl_mul]
  one X := Arr.ext rfl rfl fun x => smulEl_one (pr0 X x)

/-! ## Strictly associative Kronecker Tensor on N via matEntry -/

private def basisVec (m j : ℕ) : Fin m → KB :=
  fun i => if i.val = j then 1 else 0

private def matEntry (f : N.Arr) (i j : ℕ) : KB :=
  if hi : i < f.tgt.down then
    if j < f.src.down then
      (arrLin f (basisVec f.src.down j)) ⟨i, hi⟩
    else 0
  else 0

private lemma vec_eq_sum_basis (m : ℕ) (v : Fin m → KB) :
    v = ∑ j : Fin m, v j • basisVec m j.val := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hbi; simp [show i.val ≠ b.val from fun h => hbi (Fin.ext h).symm]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma arrLin_apply_eq_sum (f : N.Arr) (v : Fin f.src.down → KB) (i : Fin f.tgt.down) :
    arrLin f v i = ∑ j : Fin f.src.down, matEntry f i.val j.val * v j := by
  conv_lhs => rw [vec_eq_sum_basis f.src.down v]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  simp [matEntry, i.isLt, j.isLt]

private lemma arr_ext_mat {f g : N.Arr} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (hmat : ∀ i j, matEntry f i j = matEntry g i j) : f = g := by
  refine Arr.ext hs ht fun x => ?_
  rw [← f.good.1 x, ← g.good.1 x]
  have hf := pr0_self f.tgt (f.good.2.1 (pr0 f.src x))
  have hg := pr0_self g.tgt (g.good.2.1 (pr0 g.src x))
  rw [← hf, ← hg]
  cases f with | mk fs ft fr fg =>
  cases g with | mk gs gt gr gg =>
  simp only at hs ht
  subst hs; subst ht
  change mkEl ft.down (arrLin ⟨fs, ft, fr, fg⟩ (x.down fs.down)) =
         mkEl ft.down (arrLin ⟨fs, ft, gr, gg⟩ (x.down fs.down))
  congr 1
  ext i
  rw [arrLin_apply_eq_sum, arrLin_apply_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hmat i.val j.val]

private abbrev arrOfMat (m n : ℕ) (M : ℕ → ℕ → KB) : N.Arr where
  src := ULift.up m
  tgt := ULift.up n
  run := mkArrFun m n
    { toFun := fun v i => ∑ j : Fin m, M i.val j.val * v j
      map_add' := fun x y => by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [RingHom.id_apply]; ring }
  good := mkArrFun_mem m n _

private lemma matEntry_arrOfMat (m n : ℕ) (M : ℕ → ℕ → KB) (i j : ℕ) :
    matEntry (arrOfMat m n M) i j = if i < n ∧ j < m then M i j else 0 := by
  unfold matEntry
  by_cases hi : i < n
  · by_cases hj : j < m
    · simp only [arrOfMat, hi, hj, and_self, ↓reduceDIte, ↓reduceIte]
      change (mkEl n (fun i' => ∑ k : Fin m, M i'.val k.val * (mkEl m (basisVec m j)).down m k)).down n ⟨i, hi⟩ = M i j
      rw [mkEl_apply_same, mkEl_apply_same]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp [basisVec]
      · intro k _ hkj
        have : k.val ≠ j := fun h => hkj (Fin.ext h)
        simp [basisVec, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [arrOfMat, hi, hj]
  · simp [arrOfMat, hi]

private lemma matEntry_id (X : N.Ob) (i j : ℕ) :
    matEntry X.id i j = if i < X.down ∧ i = j then 1 else 0 := by
  unfold matEntry
  by_cases hi : i < X.down
  · by_cases hj : j < X.down
    · simp only [Ob.tgt_id, Ob.src_id, hi, hj, ↓reduceDIte, ↓reduceIte]
      change (pr0 X (mkEl X.down (basisVec X.down j))).down X.down ⟨i, hi⟩ = _
      simp [pr0, mkEl, basisVec]
    · simp only [Ob.tgt_id, Ob.src_id, hi, hj, ↓reduceDIte, ↓reduceIte]
      have : i ≠ j := by omega
      simp [this]
  · simp [Ob.tgt_id, hi]

private lemma matEntry_comp {f g : N.Arr} (hm : g.tgt = f.src) (i k : ℕ) :
    matEntry (f.comp g) i k = ∑ j : Fin g.tgt.down, matEntry f i j.val * matEntry g j.val k := by
  by_cases hi : i < f.tgt.down
  · by_cases hk : k < g.src.down
    · have hlhs : matEntry (f.comp g) i k =
          (arrLin f (arrLin g (basisVec g.src.down k) ∘ Fin.cast (congrArg ULift.down hm.symm))) ⟨i, hi⟩ := by
        unfold matEntry
        simp only [Arr.tgt_comp, Arr.src_comp, hi, hk, ↓reduceDIte, ↓reduceIte]
        change (f (g (mkEl g.src.down (basisVec g.src.down k)))).down f.tgt.down ⟨i, hi⟩ = _
        have hg1 := pr0_self g.tgt (g.good.2.1 (mkEl g.src.down (basisVec g.src.down k)))
        rw [← hg1]
        cases f with | mk fs ft fr fg =>
        cases g with | mk gs gt gr gg =>
        simp only at hm
        subst hm
        rfl
      rw [hlhs, arrLin_apply_eq_sum]
      cases f with | mk fs ft fr fg =>
      cases g with | mk gs gt gr gg =>
      simp only at hm
      subst hm
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [matEntry, j.isLt, hk]
    · have h0 : ∀ j : Fin g.tgt.down, matEntry g j.val k = 0 := fun j => by
        simp [matEntry, hk]
      simp [matEntry, Arr.src_comp, hk, h0]
  · have h0 : ∀ j : Fin g.tgt.down, matEntry f i j.val = 0 := fun j => by
      simp [matEntry, hi]
    simp [matEntry, Arr.tgt_comp, hi, h0]

private lemma matEntry_add {f g : N.Arr} (p : f.Par g) (i j : ℕ) :
    matEntry (f + g) i j = matEntry f i j + matEntry g i j := by
  by_cases hi : i < f.tgt.down
  · by_cases hj : j < f.src.down
    · have hi' : i < g.tgt.down := p.tgt ▸ hi
      have hj' : j < g.src.down := p.src ▸ hj
      unfold matEntry
      have h1 : (f + g).tgt = f.tgt := rfl
      have h2 : (f + g).src = f.src := rfl
      simp only [h1, h2, hi, hj, hi', hj', ↓reduceDIte, ↓reduceIte]
      change ((f + g) (mkEl f.src.down (basisVec f.src.down j))).down f.tgt.down ⟨i, hi⟩ = _
      rw [Arr.add_apply p]
      cases f with | mk fs ft fr fg =>
      cases g with | mk gs gt gr gg =>
      obtain ⟨hs, ht⟩ := p
      dsimp only at hs ht; subst hs; subst ht; rfl
    · have hj' : ¬ j < g.src.down := p.src ▸ hj
      have hj0 : ¬ j < (f + g).src.down := hj
      simp [matEntry, hi, hj, hj', hj0]
  · have hi' : ¬ i < g.tgt.down := p.tgt ▸ hi
    have hi0 : ¬ i < (f + g).tgt.down := hi
    simp [matEntry, hi, hi', hi0]

private abbrev kronArr (f g : N.Arr) : N.Arr :=
  arrOfMat (f.src.down * g.src.down) (f.tgt.down * g.tgt.down)
    (fun i j => matEntry f (i / g.tgt.down) (j / g.src.down) *
                matEntry g (i % g.tgt.down) (j % g.src.down))

private lemma matEntry_kron (f g : N.Arr) (i j : ℕ) :
    matEntry (kronArr f g) i j =
      if i < f.tgt.down * g.tgt.down ∧ j < f.src.down * g.src.down then
        matEntry f (i / g.tgt.down) (j / g.src.down) *
        matEntry g (i % g.tgt.down) (j % g.src.down)
      else 0 :=
  matEntry_arrOfMat ..

private lemma mul_right_add_div {a b c : ℕ} (hb : 0 < b) (hc : c < b) :
    (a * b + c) / b = a := by
  rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hc, add_zero]

private lemma mul_right_add_mod {a b c : ℕ} (hc : c < b) :
    (a * b + c) % b = c := by
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

private lemma div_mod_assoc_mid (k b c : ℕ) : (k / c) % b = (k % (b * c)) / c := by
  by_cases hc : c = 0
  · subst hc; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hcpos := Nat.pos_of_ne_zero hc
  have hbpos := Nat.pos_of_ne_zero hb
  have h1 : k = c * (k / (b * c) * b) + k % (b * c) := by
    have h0 := (Nat.div_add_mod k (b * c)).symm
    linarith [show b * c * (k / (b * c)) = c * (k / (b * c) * b) by ring]
  have h2 : k / c = (k / (b * c)) * b + (k % (b * c)) / c := by
    conv_lhs => rw [h1]
    rw [Nat.mul_add_div hcpos]
  rw [h2, mul_comm (k / (b * c)) b, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hcpos).mpr
    (Nat.mod_lt k (Nat.mul_pos hbpos hcpos)))

private abbrev obMonoidN : Monoid N.Ob where
  one := ULift.up 1
  mul X Y := ULift.up (X.down * Y.down)
  mul_assoc X Y Z := ULift.ext (Nat.mul_assoc X.down Y.down Z.down)
  one_mul X := ULift.ext (Nat.one_mul X.down)
  mul_one X := ULift.ext (Nat.mul_one X.down)

private abbrev arrMonoidN : Monoid N.Arr where
  one := Sheet.Ob.id (C := N) (ULift.up 1)
  mul := kronArr
  mul_assoc f g h := by
    refine arr_ext_mat (ULift.ext (Nat.mul_assoc _ _ _)) (ULift.ext (Nat.mul_assoc _ _ _))
      fun i j => ?_
    change matEntry (kronArr (kronArr f g) h) i j = matEntry (kronArr f (kronArr g h)) i j
    rw [matEntry_kron (kronArr f g) h, matEntry_kron f (kronArr g h)]
    dsimp only
    by_cases hcond : i < (f.tgt.down * g.tgt.down) * h.tgt.down ∧
                     j < (f.src.down * g.src.down) * h.src.down
    · have hcond' : i < f.tgt.down * (g.tgt.down * h.tgt.down) ∧
                    j < f.src.down * (g.src.down * h.src.down) := by
        simpa [Nat.mul_assoc] using hcond
      simp only [hcond, hcond', ↓reduceIte]
      have hht : 0 < h.tgt.down := by
        rcases Nat.eq_zero_or_pos h.tgt.down with hz | hp
        · simp [hz] at hcond
        · exact hp
      have hhs : 0 < h.src.down := by
        rcases Nat.eq_zero_or_pos h.src.down with hz | hp
        · simp [hz] at hcond
        · exact hp
      have hgt : 0 < g.tgt.down := by
        rcases Nat.eq_zero_or_pos g.tgt.down with hz | hp
        · simp [hz] at hcond
        · exact hp
      have hgs : 0 < g.src.down := by
        rcases Nat.eq_zero_or_pos g.src.down with hz | hp
        · simp [hz] at hcond
        · exact hp
      have hi1 : i / h.tgt.down < f.tgt.down * g.tgt.down :=
        (Nat.div_lt_iff_lt_mul hht).mpr hcond.1
      have hj1 : j / h.src.down < f.src.down * g.src.down :=
        (Nat.div_lt_iff_lt_mul hhs).mpr hcond.2
      have hi2 : i % (g.tgt.down * h.tgt.down) < g.tgt.down * h.tgt.down :=
        Nat.mod_lt i (Nat.mul_pos hgt hht)
      have hj2 : j % (g.src.down * h.src.down) < g.src.down * h.src.down :=
        Nat.mod_lt j (Nat.mul_pos hgs hhs)
      rw [matEntry_kron, matEntry_kron]
      simp only [hi1, hj1, hi2, hj2, and_self, ↓reduceIte]
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
          mul_comm h.tgt.down g.tgt.down, mul_comm h.src.down g.src.down,
          div_mod_assoc_mid, div_mod_assoc_mid,
          Nat.mod_mul_left_mod, Nat.mod_mul_left_mod, mul_assoc]
    · have hcond' : ¬ (i < f.tgt.down * (g.tgt.down * h.tgt.down) ∧
                       j < f.src.down * (g.src.down * h.src.down)) := by
        simpa [Nat.mul_assoc] using hcond
      simp [hcond, hcond']
  one_mul f := by
    refine arr_ext_mat (ULift.ext (Nat.one_mul _)) (ULift.ext (Nat.one_mul _)) fun i j => ?_
    change matEntry (kronArr (Sheet.Ob.id (C := N) (ULift.up 1)) f) i j = matEntry f i j
    rw [matEntry_kron]
    by_cases hcond : i < f.tgt.down ∧ j < f.src.down
    · have hi0 : i / f.tgt.down = 0 := Nat.div_eq_of_lt hcond.1
      have hj0 : j / f.src.down = 0 := Nat.div_eq_of_lt hcond.2
      have him : i % f.tgt.down = i := Nat.mod_eq_of_lt hcond.1
      have hjm : j % f.src.down = j := Nat.mod_eq_of_lt hcond.2
      simp only [Ob.tgt_id, Ob.src_id, Nat.one_mul, hcond, ↓reduceIte, hi0, hj0, him, hjm,
        matEntry_id]
      simp
    · simp only [Ob.tgt_id, Ob.src_id, Nat.one_mul, hcond, ↓reduceIte]
      unfold matEntry
      by_cases hi : i < f.tgt.down
      · have hj : ¬ j < f.src.down := fun h => hcond ⟨hi, h⟩
        simp [hi, hj]
      · simp [hi]
  mul_one f := by
    refine arr_ext_mat (ULift.ext (Nat.mul_one _)) (ULift.ext (Nat.mul_one _)) fun i j => ?_
    change matEntry (kronArr f (Sheet.Ob.id (C := N) (ULift.up 1))) i j = matEntry f i j
    rw [matEntry_kron]
    by_cases hcond : i < f.tgt.down ∧ j < f.src.down
    · simp only [Ob.tgt_id, Ob.src_id, Nat.mul_one, hcond, ↓reduceIte, Nat.div_one, Nat.mod_one,
        matEntry_id]
      simp
    · simp only [Ob.tgt_id, Ob.src_id, Nat.mul_one, hcond, ↓reduceIte]
      unfold matEntry
      by_cases hi : i < f.tgt.down
      · have hj : ¬ j < f.src.down := fun h => hcond ⟨hi, h⟩
        simp [hi, hj]
      · simp [hi]

private abbrev braidArr (X Y : N.Ob) : N.Arr :=
  arrOfMat (X.down * Y.down) (Y.down * X.down)
    (fun i j => if i / X.down = j % Y.down ∧ i % X.down = j / Y.down then 1 else 0)

private lemma matEntry_braid (X Y : N.Ob) (i j : ℕ) :
    matEntry (braidArr X Y) i j =
      if i < Y.down * X.down ∧ j < X.down * Y.down ∧
         i / X.down = j % Y.down ∧ i % X.down = j / Y.down
      then 1 else 0 := by
  rw [braidArr, matEntry_arrOfMat]
  split_ifs <;> tauto

instance instTensorN : N.Tensor where
  obMonoid := obMonoidN
  arrMonoid := arrMonoidN
  braid := braidArr
  src_mul _ _ := rfl
  tgt_mul _ _ := rfl
  id_one := rfl
  id_mul X Y := by
    refine arr_ext_mat rfl rfl fun i j => ?_
    change matEntry (Sheet.Ob.id (C := N) (ULift.up (X.down * Y.down))) i j = matEntry (kronArr X.id Y.id) i j
    rw [matEntry_id, matEntry_kron]
    by_cases hcond : i < X.down * Y.down ∧ j < X.down * Y.down
    · have hY : 0 < Y.down := by
        rcases Nat.eq_zero_or_pos Y.down with hz | hp
        · simp [hz] at hcond
        · exact hp
      have hiX : i / Y.down < X.down := (Nat.div_lt_iff_lt_mul hY).mpr hcond.1
      have hiY : i % Y.down < Y.down := Nat.mod_lt i hY
      simp only [Ob.tgt_id, Ob.src_id, hcond, ↓reduceIte, matEntry_id, hiX, hiY, true_and]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : ¬ (i / Y.down = j / Y.down ∧ i % Y.down = j % Y.down) := by
          rintro ⟨hd, hm⟩
          apply hij
          rw [← Nat.div_add_mod i Y.down, ← Nat.div_add_mod j Y.down, hd, hm]
        by_cases hd : i / Y.down = j / Y.down
        · have hm : i % Y.down ≠ j % Y.down := fun h => hne ⟨hd, h⟩
          simp [hij, hd, hm]
        · simp [hij, hd]
    · simp only [Ob.tgt_id, Ob.src_id, hcond, ↓reduceIte]
      by_cases hi : i < X.down * Y.down
      · have hj : ¬ j < X.down * Y.down := fun h => hcond ⟨hi, h⟩
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp [hi, hij]
      · simp [hi]
  comp_mul_comp {f g h k} hfg hhk := by
    refine arr_ext_mat rfl rfl fun i l => ?_
    change matEntry (kronArr (f.comp g) (h.comp k)) i l =
           matEntry ((kronArr f h).comp (kronArr g k)) i l
    have hmid : (kronArr g k).tgt = (kronArr f h).src :=
      ULift.ext (show g.tgt.down * k.tgt.down = f.src.down * h.src.down by rw [congrArg ULift.down hfg, congrArg ULift.down hhk])
    rw [matEntry_kron, matEntry_comp hmid]
    by_cases hcond : i < f.tgt.down * h.tgt.down ∧ l < g.src.down * k.src.down
    · simp only [Arr.tgt_comp, Arr.src_comp, hcond, and_self, ↓reduceIte]
      rw [matEntry_comp hfg, matEntry_comp hhk, Finset.sum_mul_sum]
      have hsum_eq :
          ∑ p ∈ (Finset.univ : Finset (Fin g.tgt.down)) ×ˢ (Finset.univ : Finset (Fin k.tgt.down)),
            (matEntry f (i / h.tgt.down) p.1.val * matEntry g p.1.val (l / k.src.down)) *
            (matEntry h (i % h.tgt.down) p.2.val * matEntry k p.2.val (l % k.src.down)) =
          ∑ m : Fin (g.tgt.down * k.tgt.down),
            matEntry (kronArr f h) i m.val * matEntry (kronArr g k) m.val l := by
        symm
        refine Finset.sum_bij
          (fun (m : Fin (g.tgt.down * k.tgt.down)) _ =>
            ((⟨m.val / k.tgt.down, (Nat.div_lt_iff_lt_mul (by
              rcases Nat.eq_zero_or_pos k.tgt.down with hz | hp
              · exact False.elim (by simpa [hz] using m.isLt)
              · exact hp)).mpr (by simpa [Nat.mul_comm] using m.isLt)⟩ : Fin g.tgt.down),
             (⟨m.val % k.tgt.down, Nat.mod_lt m.val (by
              rcases Nat.eq_zero_or_pos k.tgt.down with hz | hp
              · exact False.elim (by simpa [hz] using m.isLt)
              · exact hp)⟩ : Fin k.tgt.down)))
          (fun _ _ => Finset.mem_univ _)
          (fun m₁ _ m₂ _ heq => by
            have h1 : m₁.val / k.tgt.down = m₂.val / k.tgt.down := congrArg (fun p => p.1.val) heq
            have h2 : m₁.val % k.tgt.down = m₂.val % k.tgt.down := congrArg (fun p => p.2.val) heq
            exact Fin.ext (by rw [← Nat.div_add_mod m₁.val k.tgt.down,
              ← Nat.div_add_mod m₂.val k.tgt.down, h1, h2]))
          (fun ⟨a, b⟩ _ => by
            refine ⟨⟨a.val * k.tgt.down + b.val, ?_⟩, Finset.mem_univ _, ?_⟩
            · have ha : a.val + 1 ≤ g.tgt.down := a.isLt
              calc a.val * k.tgt.down + b.val
                  < a.val * k.tgt.down + k.tgt.down := Nat.add_lt_add_left b.isLt _
                _ = (a.val + 1) * k.tgt.down := by ring
                _ ≤ g.tgt.down * k.tgt.down := Nat.mul_le_mul_right _ ha
            · ext
              · dsimp
                exact mul_right_add_div (Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt) b.isLt
              · dsimp
                exact mul_right_add_mod b.isLt)
          (fun m _ => by
            rw [matEntry_kron, matEntry_kron]
            have hm1 : m.val < f.src.down * h.src.down := by
              rw [← congrArg ULift.down hfg, ← congrArg ULift.down hhk]; exact m.isLt
            simp only [hcond.1, hcond.2, m.isLt, hm1, and_self, ↓reduceIte]
            have hhk' : k.tgt.down = h.src.down := congrArg ULift.down hhk
            rw [show m.val / h.src.down = m.val / k.tgt.down from congrArg (m.val / ·) hhk'.symm,
                show m.val % h.src.down = m.val % k.tgt.down from congrArg (m.val % ·) hhk'.symm]
            ring)
      rw [← Finset.sum_product', hsum_eq]
    · simp only [Arr.tgt_comp, Arr.src_comp, hcond, and_self, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro m _
      rw [matEntry_kron, matEntry_kron]
      by_cases hi : i < f.tgt.down * h.tgt.down
      · have hl : ¬ l < g.src.down * k.src.down := fun h => hcond ⟨hi, h⟩
        simp [hl]
      · simp [hi]
  addMul {f g} p h := by
    refine arr_ext_mat rfl rfl fun i j => ?_
    have hp' : (kronArr f h).Par (kronArr g h) :=
      ⟨ULift.ext (show f.src.down * h.src.down = g.src.down * h.src.down by rw [congrArg ULift.down p.src]),
       ULift.ext (show f.tgt.down * h.tgt.down = g.tgt.down * h.tgt.down by rw [congrArg ULift.down p.tgt])⟩
    change matEntry (kronArr (f + g) h) i j = matEntry (kronArr f h + kronArr g h) i j
    rw [matEntry_add hp', matEntry_kron, matEntry_kron, matEntry_kron]
    simp only [Arr.tgt_add, Arr.src_add, congrArg ULift.down p.src, congrArg ULift.down p.tgt]
    split_ifs
    · rw [matEntry_add p, add_mul]
    · simp
  braid_on X Y := ⟨rfl, rfl⟩
  braid_braid X Y := by
    refine arr_ext_mat rfl rfl fun i k => ?_
    rw [matEntry_comp rfl, matEntry_id]
    by_cases hcond : i < Y.down * X.down ∧ k < Y.down * X.down
    · have hX : 0 < X.down := by
        rcases Nat.eq_zero_or_pos X.down with hz | hp
        · simp [hz] at hcond
        · exact hp
      have hY : 0 < Y.down := by
        rcases Nat.eq_zero_or_pos Y.down with hz | hp
        · simp [hz] at hcond
        · exact hp
      let m0 : Fin (X.down * Y.down) :=
        ⟨(i % X.down) * Y.down + i / X.down, by
          have ha : i % X.down + 1 ≤ X.down := Nat.mod_lt i hX
          have hb : i / X.down < Y.down := (Nat.div_lt_iff_lt_mul hX).mpr hcond.1
          calc (i % X.down) * Y.down + i / X.down
              < (i % X.down) * Y.down + Y.down := Nat.add_lt_add_left hb _
            _ = (i % X.down + 1) * Y.down := by ring
            _ ≤ X.down * Y.down := Nat.mul_le_mul_right _ ha⟩
      have hm0_div : m0.val / Y.down = i % X.down := by
        exact mul_right_add_div hY ((Nat.div_lt_iff_lt_mul hX).mpr hcond.1)
      have hm0_mod : m0.val % Y.down = i / X.down := by
        exact mul_right_add_mod ((Nat.div_lt_iff_lt_mul hX).mpr hcond.1)
      rw [Finset.sum_eq_single m0]
      · rw [matEntry_braid, matEntry_braid]
        simp only [hcond.1, hcond.2, m0.isLt, hm0_div, hm0_mod, true_and, ↓reduceIte, one_mul]
        change (if i % X.down = k % X.down ∧ i / X.down = k / X.down then (1 : KB) else 0) = if i < Y.down * X.down ∧ i = k then 1 else 0
        by_cases hik : i = k
        · subst hik; simp [hcond.1]
        · have hne : ¬ (i % X.down = k % X.down ∧ i / X.down = k / X.down) := by
            rintro ⟨h1, h2⟩; apply hik
            rw [← Nat.div_add_mod i X.down, ← Nat.div_add_mod k X.down, h1, h2]
          by_cases h1 : i % X.down = k % X.down
          · have h2 : i / X.down ≠ k / X.down := fun h => hne ⟨h1, h⟩
            simp [hik, h1, h2]
          · simp [hik, h1]
      · intro m _ hm
        rw [matEntry_braid]
        have hne : ¬ (i / X.down = m.val % Y.down ∧ i % X.down = m.val / Y.down) := by
          rintro ⟨h1, h2⟩; apply hm; apply Fin.ext
          rw [← Nat.div_add_mod m.val Y.down, ← h1, ← h2]
          dsimp [m0]; ring
        split_ifs with hc
        · exact absurd ⟨hc.2.2.1, hc.2.2.2⟩ hne
        · simp
      · intro h; exact absurd (Finset.mem_univ m0) h
    · have h0 : ∀ m : Fin (X.down * Y.down),
          matEntry (braidArr X Y) i m.val * matEntry (braidArr Y X) m.val k = 0 := fun m => by
        rw [matEntry_braid, matEntry_braid]
        by_cases hi : i < Y.down * X.down
        · have hk : ¬ k < Y.down * X.down := fun h => hcond ⟨hi, h⟩
          simp [hk]
        · simp [hi]
      rw [Finset.sum_eq_zero (fun m _ => h0 m)]
      by_cases hi : i < Y.down * X.down
      · have hk : ¬ k < Y.down * X.down := fun h => hcond ⟨hi, h⟩
        have hik : i ≠ k := fun h => hk (h ▸ hi)
        simp [hi, hik]
      · simp [hi]
  braid_nat f g := by
    refine arr_ext_mat rfl rfl fun i l => ?_
    change matEntry ((braidArr f.tgt g.tgt).comp (kronArr f g)) i l =
           matEntry ((kronArr g f).comp (braidArr f.src g.src)) i l
    rw [matEntry_comp rfl, matEntry_comp rfl]
    by_cases hcond : i < g.tgt.down * f.tgt.down ∧ l < f.src.down * g.src.down
    · have hft : 0 < f.tgt.down := by
        exact Nat.pos_of_ne_zero fun hz => by simp [hz] at hcond
      have hgt : 0 < g.tgt.down := by
        exact Nat.pos_of_ne_zero fun hz => by simp [hz] at hcond
      have hfs : 0 < f.src.down := by
        exact Nat.pos_of_ne_zero fun hz => by simp [hz] at hcond
      have hgs : 0 < g.src.down := by
        exact Nat.pos_of_ne_zero fun hz => by simp [hz] at hcond
      let m1 : Fin (f.tgt.down * g.tgt.down) :=
        ⟨(i % f.tgt.down) * g.tgt.down + i / f.tgt.down, by
          have ha : i % f.tgt.down + 1 ≤ f.tgt.down := Nat.mod_lt i hft
          have hb : i / f.tgt.down < g.tgt.down := (Nat.div_lt_iff_lt_mul hft).mpr hcond.1
          calc (i % f.tgt.down) * g.tgt.down + i / f.tgt.down
              < (i % f.tgt.down) * g.tgt.down + g.tgt.down := Nat.add_lt_add_left hb _
            _ = (i % f.tgt.down + 1) * g.tgt.down := by ring
            _ ≤ f.tgt.down * g.tgt.down := Nat.mul_le_mul_right _ ha⟩
      let m2 : Fin (g.src.down * f.src.down) :=
        ⟨(l % g.src.down) * f.src.down + l / g.src.down, by
          have ha : l % g.src.down + 1 ≤ g.src.down := Nat.mod_lt l hgs
          have hb : l / g.src.down < f.src.down := (Nat.div_lt_iff_lt_mul hgs).mpr hcond.2
          calc (l % g.src.down) * f.src.down + l / g.src.down
              < (l % g.src.down) * f.src.down + f.src.down := Nat.add_lt_add_left hb _
            _ = (l % g.src.down + 1) * f.src.down := by ring
            _ ≤ g.src.down * f.src.down := Nat.mul_le_mul_right _ ha⟩
      have hm1_div : m1.val / g.tgt.down = i % f.tgt.down := by
        exact mul_right_add_div hgt ((Nat.div_lt_iff_lt_mul hft).mpr hcond.1)
      have hm1_mod : m1.val % g.tgt.down = i / f.tgt.down := by
        exact mul_right_add_mod ((Nat.div_lt_iff_lt_mul hft).mpr hcond.1)
      have hm2_div : m2.val / f.src.down = l % g.src.down := by
        exact mul_right_add_div hfs ((Nat.div_lt_iff_lt_mul hgs).mpr hcond.2)
      have hm2_mod : m2.val % f.src.down = l / g.src.down := by
        exact mul_right_add_mod ((Nat.div_lt_iff_lt_mul hgs).mpr hcond.2)
      rw [Finset.sum_eq_single m1, Finset.sum_eq_single m2]
      · rw [matEntry_braid, matEntry_kron, matEntry_kron, matEntry_braid]
        simp only [hcond.1, hcond.2, m1.isLt, m2.isLt, hm1_div, hm1_mod, hm2_div, hm2_mod,
          true_and, ↓reduceIte, one_mul, mul_one]
        ring
      · intro m _ hm
        rw [matEntry_braid]
        have hne : ¬ (m.val / f.src.down = l % g.src.down ∧ m.val % f.src.down = l / g.src.down) := by
          rintro ⟨h1, h2⟩; apply hm; apply Fin.ext
          rw [← Nat.div_add_mod m.val f.src.down, h1, h2]; dsimp [m2]; ring
        split_ifs with hc
        · exact absurd ⟨hc.2.2.1, hc.2.2.2⟩ hne
        · simp
      · intro h; exact absurd (Finset.mem_univ m2) h
      · intro m _ hm
        rw [matEntry_braid]
        have hne : ¬ (i / f.tgt.down = m.val % g.tgt.down ∧ i % f.tgt.down = m.val / g.tgt.down) := by
          rintro ⟨h1, h2⟩; apply hm; apply Fin.ext
          rw [← Nat.div_add_mod m.val g.tgt.down, ← h1, ← h2]; dsimp [m1]; ring
        split_ifs with hc
        · exact absurd ⟨hc.2.2.1, hc.2.2.2⟩ hne
        · simp
      · intro h; exact absurd (Finset.mem_univ m1) h
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro m _
        rw [matEntry_kron, matEntry_braid]
        by_cases hi : i < g.tgt.down * f.tgt.down
        · have hl : ¬ l < f.src.down * g.src.down := fun h => hcond ⟨hi, h⟩
          simp [hl]
        · simp [hi]
      · intro m _
        rw [matEntry_braid, matEntry_kron]
        by_cases hi : i < g.tgt.down * f.tgt.down
        · have hl : ¬ l < f.src.down * g.src.down := fun h => hcond ⟨hi, h⟩
          simp [hl]
        · simp [hi]
  braid_mul X Y Z := by
    have hsrc : (ULift.up (X.down * Y.down * Z.down) : N.Ob) =
        ULift.up (X.down * (Y.down * Z.down)) := ULift.ext (Nat.mul_assoc _ _ _)
    have htgt : (ULift.up (Z.down * (X.down * Y.down)) : N.Ob) =
        ULift.up (Z.down * X.down * Y.down) := ULift.ext (Nat.mul_assoc _ _ _).symm
    refine arr_ext_mat hsrc htgt fun i l => ?_
    have hmid : (kronArr X.id (braidArr Y Z)).tgt = (kronArr (braidArr X Z) Y.id).src :=
      ULift.ext (show X.down * (Z.down * Y.down) = (X.down * Z.down) * Y.down by ring)
    change matEntry (braidArr (ULift.up (X.down * Y.down)) Z) i l =
           matEntry ((kronArr (braidArr X Z) Y.id).comp (kronArr X.id (braidArr Y Z))) i l
    rw [matEntry_comp hmid, matEntry_braid]
    by_cases hcond : i < Z.down * (X.down * Y.down) ∧ l < (X.down * Y.down) * Z.down
    · have hX : 0 < X.down := by
        exact Nat.pos_of_ne_zero fun hz => by simp [hz] at hcond
      have hY : 0 < Y.down := by
        exact Nat.pos_of_ne_zero fun hz => by simp [hz] at hcond
      have hZ : 0 < Z.down := by
        exact Nat.pos_of_ne_zero fun hz => by simp [hz] at hcond
      have hi' : i < (Z.down * X.down) * Y.down := by simpa [Nat.mul_assoc] using hcond.1
      have hl' : l < X.down * (Y.down * Z.down) := by simpa [Nat.mul_assoc] using hcond.2
      let m0 : Fin (X.down * (Z.down * Y.down)) :=
        ⟨((i / Y.down) % X.down) * (Z.down * Y.down) + ((i / Y.down) / X.down) * Y.down + i % Y.down, by
          have ha : (i / Y.down) % X.down + 1 ≤ X.down := Nat.mod_lt _ hX
          have hb : (i / Y.down) / X.down + 1 ≤ Z.down := by
            rw [Nat.div_div_eq_div_mul, mul_comm Y.down X.down]
            exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos hX hY)).mpr hcond.1
          have hc : i % Y.down < Y.down := Nat.mod_lt i hY
          calc ((i / Y.down) % X.down) * (Z.down * Y.down) + ((i / Y.down) / X.down) * Y.down + i % Y.down
              < ((i / Y.down) % X.down) * (Z.down * Y.down) + ((i / Y.down) / X.down) * Y.down + Y.down := by omega
            _ = ((i / Y.down) % X.down) * (Z.down * Y.down) + (((i / Y.down) / X.down) + 1) * Y.down := by ring
            _ ≤ ((i / Y.down) % X.down) * (Z.down * Y.down) + Z.down * Y.down := by
                exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _
            _ = (((i / Y.down) % X.down) + 1) * (Z.down * Y.down) := by ring
            _ ≤ X.down * (Z.down * Y.down) := Nat.mul_le_mul_right _ ha⟩
      have hm0_modY : m0.val % Y.down = i % Y.down := by
        dsimp [m0]
        rw [show ((i / Y.down) % X.down) * (Z.down * Y.down) + ((i / Y.down) / X.down) * Y.down =
            (((i / Y.down) % X.down) * Z.down + (i / Y.down) / X.down) * Y.down by ring]
        exact mul_right_add_mod (Nat.mod_lt i hY)
      have hm0_divY : m0.val / Y.down = ((i / Y.down) % X.down) * Z.down + (i / Y.down) / X.down := by
        dsimp [m0]
        rw [show ((i / Y.down) % X.down) * (Z.down * Y.down) + ((i / Y.down) / X.down) * Y.down =
            (((i / Y.down) % X.down) * Z.down + (i / Y.down) / X.down) * Y.down by ring]
        exact mul_right_add_div hY (Nat.mod_lt i hY)
      have hm0_divY_divZ : (m0.val / Y.down) / Z.down = (i / Y.down) % X.down := by
        rw [hm0_divY]
        have hb : (i / Y.down) / X.down < Z.down := by
          rw [Nat.div_div_eq_div_mul, mul_comm Y.down X.down]
          exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos hX hY)).mpr hcond.1
        exact mul_right_add_div hZ hb
      have hm0_divY_modZ : (m0.val / Y.down) % Z.down = (i / Y.down) / X.down := by
        rw [hm0_divY]
        have hb : (i / Y.down) / X.down < Z.down := by
          rw [Nat.div_div_eq_div_mul, mul_comm Y.down X.down]
          exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos hX hY)).mpr hcond.1
        exact mul_right_add_mod hb
      have hm0_divZY : m0.val / (Z.down * Y.down) = (i / Y.down) % X.down := by
        calc m0.val / (Z.down * Y.down) = m0.val / (Y.down * Z.down) := congrArg (m0.val / ·) (mul_comm Z.down Y.down)
          _ = (m0.val / Y.down) / Z.down := (Nat.div_div_eq_div_mul _ _ _).symm
          _ = (i / Y.down) % X.down := hm0_divY_divZ
      have hm0_modZY : m0.val % (Z.down * Y.down) = ((i / Y.down) / X.down) * Y.down + i % Y.down := by
        dsimp [m0]
        rw [add_assoc]
        apply mul_right_add_mod
        have hlt : ((i / Y.down) / X.down) * Y.down + i % Y.down < Z.down * Y.down := by
          have hb : (i / Y.down) / X.down + 1 ≤ Z.down := by
            rw [Nat.div_div_eq_div_mul, mul_comm Y.down X.down]
            exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos hX hY)).mpr hcond.1
          calc ((i / Y.down) / X.down) * Y.down + i % Y.down
              < ((i / Y.down) / X.down) * Y.down + Y.down := Nat.add_lt_add_left (Nat.mod_lt i hY) _
            _ = ((i / Y.down) / X.down + 1) * Y.down := by ring
            _ ≤ Z.down * Y.down := Nat.mul_le_mul_right _ hb
        exact hlt
      have hm0_modZY_divY : (m0.val % (Z.down * Y.down)) / Y.down = (i / Y.down) / X.down := by
        rw [hm0_modZY]; exact mul_right_add_div hY (Nat.mod_lt i hY)
      have hm0_modZY_modY : (m0.val % (Z.down * Y.down)) % Y.down = i % Y.down := by
        rw [hm0_modZY]; exact mul_right_add_mod (Nat.mod_lt i hY)
      symm
      change ∑ m : Fin (X.down * (Z.down * Y.down)), matEntry (kronArr (braidArr X Z) Y.id) i m.val * matEntry (kronArr X.id (braidArr Y Z)) m.val l = _
      rw [Finset.sum_eq_single m0]
      · rw [matEntry_kron, matEntry_kron]
        have hm0' : m0.val < (X.down * Z.down) * Y.down := by
          simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using m0.isLt
        simp only [Ob.tgt_id, Ob.src_id, braidArr, arrOfMat, hi', hm0', m0.isLt, hl',
          and_self, ↓reduceIte]
        rw [matEntry_braid, matEntry_id, matEntry_id, matEntry_braid]
        have hi_divY : i / Y.down < Z.down * X.down := (Nat.div_lt_iff_lt_mul hY).mpr hi'
        have hm0_divY_lt : m0.val / Y.down < X.down * Z.down := (Nat.div_lt_iff_lt_mul hY).mpr hm0'
        have hi_modY : i % Y.down < Y.down := Nat.mod_lt i hY
        have hm0_divZY_lt : m0.val / (Z.down * Y.down) < X.down :=
          (Nat.div_lt_iff_lt_mul (Nat.mul_pos hZ hY)).mpr m0.isLt
        have hm0_modZY_lt : m0.val % (Z.down * Y.down) < Z.down * Y.down :=
          Nat.mod_lt m0.val (Nat.mul_pos hZ hY)
        have hl_modYZ_lt : l % (Y.down * Z.down) < Y.down * Z.down :=
          Nat.mod_lt l (Nat.mul_pos hY hZ)
        simp only [hi_divY, hm0_divY_lt, hi_modY, hm0_modY, hm0_divY_divZ, hm0_divY_modZ,
          hm0_divZY_lt, hm0_divZY, hm0_modZY_lt, hl_modYZ_lt, hm0_modZY_divY, hm0_modZY_modY,
          true_and, ↓reduceIte, one_mul, mul_one]
        have hiff :
            ((i / Y.down) % X.down = l / (Y.down * Z.down) ∧
             (i / Y.down) / X.down = (l % (Y.down * Z.down)) % Z.down ∧
             i % Y.down = (l % (Y.down * Z.down)) / Z.down) ↔
            (i / (X.down * Y.down) = l % Z.down ∧
             i % (X.down * Y.down) = l / Z.down) := by
          rw [Nat.div_div_eq_div_mul, mul_comm Y.down X.down,
              Nat.mod_mul_left_mod, ← div_mod_assoc_mid l Y.down Z.down,
              mul_comm Y.down Z.down, ← Nat.div_div_eq_div_mul l Z.down Y.down]
          constructor
          · rintro ⟨h1, h2, h3⟩
            refine ⟨h2, ?_⟩
            rw [← Nat.div_add_mod (i % (X.down * Y.down)) Y.down,
                ← div_mod_assoc_mid i X.down Y.down, Nat.mod_mul_left_mod,
                h1, h3, Nat.div_add_mod]
          · rintro ⟨h1, h2⟩
            have h3 : (i % (X.down * Y.down)) / Y.down = (l / Z.down) / Y.down := by rw [h2]
            have h4 : (i % (X.down * Y.down)) % Y.down = (l / Z.down) % Y.down := by rw [h2]
            rw [← div_mod_assoc_mid i X.down Y.down] at h3
            rw [Nat.mod_mul_left_mod] at h4
            exact ⟨h3, h1, h4⟩
        have hmodX : (i / Y.down) % X.down < X.down := Nat.mod_lt _ hX
        by_cases h1 : (i / Y.down) % X.down = l / (Y.down * Z.down)
        · by_cases h2 : (i / Y.down) / X.down = (l % (Y.down * Z.down)) % Z.down ∧
                        i % Y.down = (l % (Y.down * Z.down)) / Z.down
          · have h3 := hiff.mp ⟨h1, h2.1, h2.2⟩
            rw [if_pos ⟨hmodX, h1⟩, if_pos h2, if_pos (show i < Z.down * (X.down * Y.down) ∧ l < (X.down * Y.down) * Z.down ∧ i / (X.down * Y.down) = l % Z.down ∧ i % (X.down * Y.down) = l / Z.down from ⟨hcond.1, hcond.2, h3.1, h3.2⟩), mul_one]
          · have h3 : ¬ (i / (X.down * Y.down) = l % Z.down ∧ i % (X.down * Y.down) = l / Z.down) :=
              fun hc => h2 (hiff.mpr hc).2
            have h3' : ¬ (i < Z.down * (X.down * Y.down) ∧ l < (X.down * Y.down) * Z.down ∧
                i / (X.down * Y.down) = l % Z.down ∧ i % (X.down * Y.down) = l / Z.down) :=
              fun hc => h3 hc.2.2
            simp only [hmodX, h1, h2, h3', and_self, true_and, ↓reduceIte, mul_zero]
        · have h3 : ¬ (i / (X.down * Y.down) = l % Z.down ∧ i % (X.down * Y.down) = l / Z.down) :=
            fun hc => h1 (hiff.mpr hc).1
          have h3' : ¬ (i < Z.down * (X.down * Y.down) ∧ l < (X.down * Y.down) * Z.down ∧
              i / (X.down * Y.down) = l % Z.down ∧ i % (X.down * Y.down) = l / Z.down) :=
            fun hc => h3 hc.2.2
          simp only [hmodX, h1, h3', true_and, and_false, ↓reduceIte, zero_mul]
      · intro m _ hm
        rw [matEntry_kron]
        have hm' : m.val < (X.down * Z.down) * Y.down := by
          simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using m.isLt
        simp only [Ob.tgt_id, Ob.src_id, braidArr, arrOfMat, hi', hm', and_self, ↓reduceIte]
        rw [matEntry_braid, matEntry_id]
        have hne : ¬ ((i / Y.down) / X.down = (m.val / Y.down) % Z.down ∧
                      (i / Y.down) % X.down = (m.val / Y.down) / Z.down ∧
                      i % Y.down = m.val % Y.down) := by
          rintro ⟨h1, h2, h3⟩
          apply hm; apply Fin.ext
          have hdiv : m.val / Y.down = ((i / Y.down) % X.down) * Z.down + (i / Y.down) / X.down := by
            rw [← Nat.div_add_mod (m.val / Y.down) Z.down, ← h1, ← h2]; ring
          rw [← Nat.div_add_mod m.val Y.down, hdiv, ← h3]
          dsimp [m0]; ring
        split_ifs with hA hB
        · exact absurd ⟨hA.2.2.1, hA.2.2.2, hB.2⟩ hne
        · simp
        · simp
        · simp
      · intro h; exact absurd (Finset.mem_univ m0) h
    · have hif : (if i < Z.down * (X.down * Y.down) ∧ l < (X.down * Y.down) * Z.down ∧
          i / (X.down * Y.down) = l % Z.down ∧ i % (X.down * Y.down) = l / Z.down then (1 : KB) else 0) = 0 := by
        split_ifs with hc
        · exact absurd ⟨hc.1, hc.2.1⟩ hcond
        · rfl
      change (if i < Z.down * (X.down * Y.down) ∧ l < (X.down * Y.down) * Z.down ∧
          i / (X.down * Y.down) = l % Z.down ∧ i % (X.down * Y.down) = l / Z.down then (1 : KB) else 0) = _
      rw [hif]
      symm
      apply Finset.sum_eq_zero
      intro m _
      rw [matEntry_kron, matEntry_kron]
      dsimp only [Ob.tgt_id, Ob.src_id]
      by_cases hi : i < Z.down * (X.down * Y.down)
      · have hl : ¬ l < (X.down * Y.down) * Z.down := fun h => hcond ⟨hi, h⟩
        have hl' : ¬ l < X.down * (Y.down * Z.down) := by simpa [Nat.mul_assoc] using hl
        simp [hl']
      · have hi' : ¬ i < (Z.down * X.down) * Y.down := by simpa [Nat.mul_assoc] using hi
        simp [hi']


/-! ## Regularity (N.Reg) and HalfProductLength on N -/

private lemma cut_eq_of_slice_eq {X : N.Ob} {U V : N.Cut} (hU : U ≤ X.full) (hV : V ≤ X.full)
    (hs : slice U X.down = slice V X.down) : U = V := by
  apply Sheet.Cut.sg_injective
  ext x
  constructor
  · intro hx
    have hpx : pr0 X x = x := pr0_self X (hU hx)
    have hmem : x.down X.down ∈ slice U X.down := by
      change mkEl X.down (x.down X.down) ∈ U.sg
      exact U.adm.2.1 X x hx
    rw [hs] at hmem
    rw [← hpx]; exact hmem
  · intro hx
    have hpx : pr0 X x = x := pr0_self X (hV hx)
    have hmem : x.down X.down ∈ slice V X.down := by
      change mkEl X.down (x.down X.down) ∈ V.sg
      exact V.adm.2.1 X x hx
    rw [← hs] at hmem
    rw [← hpx]; exact hmem

instance instRegN : N.Reg where
  incl X U _ :=
    let b := Module.finBasis KB (slice U X.down)
    let φ : (Fin (Module.finrank KB (slice U X.down)) → KB) →ₗ[KB] (Fin X.down → KB) :=
      (slice U X.down).subtype.comp b.equivFun.symm.toLinearMap
    ⟨ULift.up (Module.finrank KB (slice U X.down)), X, mkArrFun _ X.down φ, mkArrFun_mem _ X.down φ⟩
  incl_tgt _ _ _ := rfl
  incl_mono X U _ := by
    let b := Module.finBasis KB (slice U X.down)
    let φ : (Fin (Module.finrank KB (slice U X.down)) → KB) →ₗ[KB] (Fin X.down → KB) :=
      (slice U X.down).subtype.comp b.equivFun.symm.toLinearMap
    apply Sheet.Cut.sg_injective; ext x; constructor
    · rintro ⟨hx, h0⟩
      change x ∈ (⊥ : AddSubgroup El0)
      rw [AddSubgroup.mem_bot]
      have hpx : pr0 (ULift.up (Module.finrank KB (slice U X.down))) x = x := pr0_self _ hx
      have hφ0 : φ (x.down (Module.finrank KB (slice U X.down))) = 0 := by
        have h1 : mkEl X.down (φ (x.down (Module.finrank KB (slice U X.down)))) = 0 :=
          AddSubgroup.mem_bot.mp h0
        have h2 := congrArg (fun z : El0 => z.down X.down) h1
        simpa [mkEl_apply_same] using h2
      have hvinj : Function.Injective φ :=
        (Submodule.injective_subtype _).comp b.equivFun.symm.injective
      have hx0 : x.down (Module.finrank KB (slice U X.down)) = 0 := hvinj (by rw [hφ0, map_zero])
      rw [← hpx]; change mkEl _ _ = 0; rw [hx0]
      apply ULift.ext; exact DFinsupp.single_zero _
    · intro hx; rw [AddSubgroup.mem_bot.mp hx]; exact ⟨zero_mem _, map_zero _⟩
  incl_im X U hU := by
    let b := Module.finBasis KB (slice U X.down)
    let φ : (Fin (Module.finrank KB (slice U X.down)) → KB) →ₗ[KB] (Fin X.down → KB) :=
      (slice U X.down).subtype.comp b.equivFun.symm.toLinearMap
    let f : N.Arr := ⟨ULift.up (Module.finrank KB (slice U X.down)), X,
      mkArrFun _ X.down φ, mkArrFun_mem _ X.down φ⟩
    refine cut_eq_of_slice_eq (X := X) (Arr.im_le_full f) hU ?_
    change slice (f.map f.src.full) X.down = slice U X.down
    rw [slice_map f le_rfl]
    ext w; simp only [Submodule.mem_map]
    constructor
    · rintro ⟨v, _, rfl⟩
      have hlin : arrLin f v = φ v := by
        change (mkEl X.down (φ ((mkEl _ v).down _))).down X.down = φ v
        rw [mkEl_apply_same, mkEl_apply_same]
      rw [hlin]
      exact (b.equivFun.symm v).2
    · intro hw
      refine ⟨b.equivFun ⟨w, hw⟩, fun m hm => mkEl_apply_ne hm _, ?_⟩
      change (mkEl X.down (φ ((mkEl _ (b.equivFun ⟨w, hw⟩)).down _))).down X.down = w
      rw [mkEl_apply_same, mkEl_apply_same]
      change ((b.equivFun.symm (b.equivFun ⟨w, hw⟩)) : Fin X.down → KB) = w
      simp

private lemma arrLin_kron_prod (f g : N.Arr) (u : Fin f.src.down → KB) (v : Fin g.src.down → KB) :
    arrLin (kronArr f g) (fun j => u ⟨j.val / g.src.down, (Nat.div_lt_iff_lt_mul (by
      rcases Nat.eq_zero_or_pos g.src.down with hz | hp
      · exact False.elim (by simpa [hz] using j.isLt)
      · exact hp)).mpr (by simpa [Nat.mul_comm] using j.isLt)⟩ *
      v ⟨j.val % g.src.down, Nat.mod_lt j.val (by
      rcases Nat.eq_zero_or_pos g.src.down with hz | hp
      · exact False.elim (by simpa [hz] using j.isLt)
      · exact hp)⟩) =
    fun i => arrLin f u ⟨i.val / g.tgt.down, (Nat.div_lt_iff_lt_mul (by
      rcases Nat.eq_zero_or_pos g.tgt.down with hz | hp
      · exact False.elim (by simpa [hz] using i.isLt)
      · exact hp)).mpr (by simpa [Nat.mul_comm] using i.isLt)⟩ *
      arrLin g v ⟨i.val % g.tgt.down, Nat.mod_lt i.val (by
      rcases Nat.eq_zero_or_pos g.tgt.down with hz | hp
      · exact False.elim (by simpa [hz] using i.isLt)
      · exact hp)⟩ := by
  ext i
  rw [arrLin_apply_eq_sum, arrLin_apply_eq_sum, arrLin_apply_eq_sum, Finset.sum_mul_sum]
  symm
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij
    (fun (j : Fin (f.src.down * g.src.down)) _ =>
      ((⟨j.val / g.src.down, (Nat.div_lt_iff_lt_mul (by
        rcases Nat.eq_zero_or_pos g.src.down with hz | hp
        · exact False.elim (by simpa [hz] using j.isLt)
        · exact hp)).mpr (by simpa [Nat.mul_comm] using j.isLt)⟩ : Fin f.src.down),
       (⟨j.val % g.src.down, Nat.mod_lt j.val (by
        rcases Nat.eq_zero_or_pos g.src.down with hz | hp
        · exact False.elim (by simpa [hz] using j.isLt)
        · exact hp)⟩ : Fin g.src.down)))
    (fun _ _ => Finset.mem_univ _)
    (fun j₁ _ j₂ _ heq => by
      have h1 : j₁.val / g.src.down = j₂.val / g.src.down := congrArg (fun p => p.1.val) heq
      have h2 : j₁.val % g.src.down = j₂.val % g.src.down := congrArg (fun p => p.2.val) heq
      exact Fin.ext (by rw [← Nat.div_add_mod j₁.val g.src.down,
        ← Nat.div_add_mod j₂.val g.src.down, h1, h2]))
    (fun ⟨a, b⟩ _ => by
      refine ⟨⟨a.val * g.src.down + b.val, ?_⟩, Finset.mem_univ _, ?_⟩
      · have ha : a.val + 1 ≤ f.src.down := a.isLt
        calc a.val * g.src.down + b.val
            < a.val * g.src.down + g.src.down := Nat.add_lt_add_left b.isLt _
          _ = (a.val + 1) * g.src.down := by ring
          _ ≤ f.src.down * g.src.down := Nat.mul_le_mul_right _ ha
      · ext
        · dsimp; exact mul_right_add_div (Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt) b.isLt
        · dsimp; exact mul_right_add_mod b.isLt)
    (fun j _ => by
      change matEntry (kronArr f g) i.val j.val * _ = _
      rw [matEntry_kron]
      simp only [i.isLt, j.isLt, and_self, ↓reduceIte]
      ring)

private lemma finrank_range_kron (f g : N.Arr) :
    Module.finrank KB (LinearMap.range (arrLin (kronArr f g))) =
      Module.finrank KB (LinearMap.range (arrLin f)) *
      Module.finrank KB (LinearMap.range (arrLin g)) := by
  let bf := Module.finBasis KB (LinearMap.range (arrLin f))
  let bg := Module.finBasis KB (LinearMap.range (arrLin g))
  let rf := Module.finrank KB (LinearMap.range (arrLin f))
  let rg := Module.finrank KB (LinearMap.range (arrLin g))
  have huf : ∀ a : Fin rf, ∃ u, arrLin f u = (bf a : Fin f.tgt.down → KB) :=
    fun a => (bf a).2
  have hvg : ∀ b : Fin rg, ∃ v, arrLin g v = (bg b : Fin g.tgt.down → KB) :=
    fun b => (bg b).2
  choose uf huf_eq using huf
  choose vg hvg_eq using hvg
  let vec : Fin rf × Fin rg → Fin (f.tgt.down * g.tgt.down) → KB :=
    fun p i =>
      (bf p.1 : Fin f.tgt.down → KB) ⟨i.val / g.tgt.down, (Nat.div_lt_iff_lt_mul (by
        rcases Nat.eq_zero_or_pos g.tgt.down with hz | hp
        · exact False.elim (by simpa [hz] using i.isLt)
        · exact hp)).mpr (by simpa [Nat.mul_comm] using i.isLt)⟩ *
      (bg p.2 : Fin g.tgt.down → KB) ⟨i.val % g.tgt.down, Nat.mod_lt i.val (by
        rcases Nat.eq_zero_or_pos g.tgt.down with hz | hp
        · exact False.elim (by simpa [hz] using i.isLt)
        · exact hp)⟩
  have hmem : ∀ p, vec p ∈ LinearMap.range (arrLin (kronArr f g)) := fun p => by
    refine ⟨fun j => uf p.1 ⟨j.val / g.src.down, (Nat.div_lt_iff_lt_mul (by
        rcases Nat.eq_zero_or_pos g.src.down with hz | hp
        · exact False.elim (by simpa [hz] using j.isLt)
        · exact hp)).mpr (by simpa [Nat.mul_comm] using j.isLt)⟩ *
      vg p.2 ⟨j.val % g.src.down, Nat.mod_lt j.val (by
        rcases Nat.eq_zero_or_pos g.src.down with hz | hp
        · exact False.elim (by simpa [hz] using j.isLt)
        · exact hp)⟩, ?_⟩
    rw [arrLin_kron_prod]
    ext i
    simp only [vec, huf_eq, hvg_eq]
  let w : Fin rf × Fin rg → LinearMap.range (arrLin (kronArr f g)) := fun p => ⟨vec p, hmem p⟩
  have hli : LinearIndependent KB w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : ∀ i : Fin (f.tgt.down * g.tgt.down),
        ∑ p : Fin rf × Fin rg, c p * vec p i = 0 := fun i => by
      have h1 := congrArg (fun z : LinearMap.range (arrLin (kronArr f g)) => (z : Fin (f.tgt.down * g.tgt.down) → KB) i) hc
      simpa [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1
    intro ⟨a, b⟩
    have h1 : ∀ i1 : Fin f.tgt.down, ∀ b' : Fin rg,
        ∑ a' : Fin rf, c (a', b') * (bf a' : Fin f.tgt.down → KB) i1 = 0 := by
      intro i1
      have hbg_lin := Fintype.linearIndependent_iff.mp bg.linearIndependent
        (fun b' => ∑ a' : Fin rf, c (a', b') * (bf a' : Fin f.tgt.down → KB) i1)
      apply hbg_lin
      apply Subtype.ext; ext i2
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply]
      have hidx : i1.val * g.tgt.down + i2.val < f.tgt.down * g.tgt.down := by
        have ha : i1.val + 1 ≤ f.tgt.down := i1.isLt
        calc i1.val * g.tgt.down + i2.val
            < i1.val * g.tgt.down + g.tgt.down := Nat.add_lt_add_left i2.isLt _
          _ = (i1.val + 1) * g.tgt.down := by ring
          _ ≤ f.tgt.down * g.tgt.down := Nat.mul_le_mul_right _ ha
      have hi := hval ⟨i1.val * g.tgt.down + i2.val, hidx⟩
      have hgpos : 0 < g.tgt.down := Nat.lt_of_le_of_lt (Nat.zero_le _) i2.isLt
      have hdiv : (i1.val * g.tgt.down + i2.val) / g.tgt.down = i1.val := mul_right_add_div hgpos i2.isLt
      have hmod : (i1.val * g.tgt.down + i2.val) % g.tgt.down = i2.val := mul_right_add_mod i2.isLt
      rw [← hi, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a' _ => ?_
      simp only [vec, mul_assoc]
      rw [show (⟨(i1.val * g.tgt.down + i2.val) / g.tgt.down, _⟩ : Fin f.tgt.down) = i1 from Fin.ext hdiv,
          show (⟨(i1.val * g.tgt.down + i2.val) % g.tgt.down, _⟩ : Fin g.tgt.down) = i2 from Fin.ext hmod]
    have hbf_lin := Fintype.linearIndependent_iff.mp bf.linearIndependent (fun a' => c (a', b))
    exact hbf_lin (by
      apply Subtype.ext; ext i1
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply]
      exact h1 i1 b) a
  have hsp : ⊤ ≤ Submodule.span KB (Set.range w) := by
    rintro ⟨y, z, rfl⟩ _
    have hbasis_span : ∀ j : Fin (f.src.down * g.src.down),
        (⟨arrLin (kronArr f g) (basisVec (f.src.down * g.src.down) j.val),
          ⟨basisVec (f.src.down * g.src.down) j.val, rfl⟩⟩ : LinearMap.range (arrLin (kronArr f g))) ∈
        Submodule.span KB (Set.range w) := by
      intro j
      have hgpos : 0 < g.src.down := by
        rcases Nat.eq_zero_or_pos g.src.down with hz | hp
        · exact False.elim (by simpa [hz] using j.isLt)
        · exact hp
      let j1 : Fin f.src.down := ⟨j.val / g.src.down, (Nat.div_lt_iff_lt_mul hgpos).mpr
        (by simpa [Nat.mul_comm] using j.isLt)⟩
      let j2 : Fin g.src.down := ⟨j.val % g.src.down, Nat.mod_lt j.val hgpos⟩
      have hcol : basisVec (f.src.down * g.src.down) j.val =
          fun k => basisVec f.src.down j1.val ⟨k.val / g.src.down, (Nat.div_lt_iff_lt_mul hgpos).mpr
            (by simpa [Nat.mul_comm] using k.isLt)⟩ *
            basisVec g.src.down j2.val ⟨k.val % g.src.down, Nat.mod_lt k.val hgpos⟩ := by
        ext k
        simp only [basisVec, j1, j2]
        by_cases hkj : k.val = j.val
        · have heqkj : k = j := Fin.ext hkj; subst heqkj; simp
        · have hne : ¬ (k.val / g.src.down = j.val / g.src.down ∧ k.val % g.src.down = j.val % g.src.down) := by
            rintro ⟨h1, h2⟩; apply hkj
            rw [← Nat.div_add_mod k.val g.src.down, ← Nat.div_add_mod j.val g.src.down, h1, h2]
          by_cases h1 : k.val / g.src.down = j.val / g.src.down
          · have h2 : k.val % g.src.down ≠ j.val % g.src.down := fun h => hne ⟨h1, h⟩
            simp [hkj, h1, h2]
          · simp [hkj, h1]
      let cf := bf.repr ⟨arrLin f (basisVec f.src.down j1.val), ⟨_, rfl⟩⟩
      let cg := bg.repr ⟨arrLin g (basisVec g.src.down j2.val), ⟨_, rfl⟩⟩
      have heq_w : (⟨arrLin (kronArr f g) (basisVec (f.src.down * g.src.down) j.val),
            ⟨_, rfl⟩⟩ : LinearMap.range (arrLin (kronArr f g))) =
          ∑ p : Fin rf × Fin rg, (cf p.1 * cg p.2) • w p := by
        apply Subtype.ext; ext i
        change (arrLin (kronArr f g) (basisVec (f.src.down * g.src.down) j.val)) i = _
        rw [hcol, arrLin_kron_prod]
        have hf_sum : arrLin f (basisVec f.src.down j1.val) =
            ∑ a : Fin rf, cf a • (bf a : Fin f.tgt.down → KB) := by
          have hsr := congrArg Subtype.val (bf.sum_repr ⟨arrLin f (basisVec f.src.down j1.val), ⟨_, rfl⟩⟩)
          change (⟨arrLin f (basisVec f.src.down j1.val), ⟨_, rfl⟩⟩ : LinearMap.range (arrLin f)).val = _
          rw [← hsr, Submodule.coe_sum]
          exact Finset.sum_congr rfl fun _ _ => rfl
        have hg_sum : arrLin g (basisVec g.src.down j2.val) =
            ∑ b : Fin rg, cg b • (bg b : Fin g.tgt.down → KB) := by
          have hsr := congrArg Subtype.val (bg.sum_repr ⟨arrLin g (basisVec g.src.down j2.val), ⟨_, rfl⟩⟩)
          change (⟨arrLin g (basisVec g.src.down j2.val), ⟨_, rfl⟩⟩ : LinearMap.range (arrLin g)).val = _
          rw [← hsr, Submodule.coe_sum]
          exact Finset.sum_congr rfl fun _ _ => rfl
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, w, vec]
        rw [hf_sum, hg_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_mul_sum,
            ← Finset.sum_product']
        refine Finset.sum_congr rfl fun p _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [heq_w]
      exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
    have hz : (⟨arrLin (kronArr f g) z, ⟨z, rfl⟩⟩ : LinearMap.range (arrLin (kronArr f g))) =
        ∑ j : Fin (f.src.down * g.src.down),
          z j • (⟨arrLin (kronArr f g) (basisVec (f.src.down * g.src.down) j.val),
            ⟨_, rfl⟩⟩ : LinearMap.range (arrLin (kronArr f g))) := by
      apply Subtype.ext
      conv_lhs => rw [vec_eq_sum_basis (f.src.down * g.src.down) z]
      simp [map_sum, map_smul]
    rw [hz]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hbasis_span j)
  let bfg : Module.Basis (Fin rf × Fin rg) KB (LinearMap.range (arrLin (kronArr f g))) :=
    Module.Basis.mk hli hsp
  rw [Module.finrank_eq_card_basis bfg, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma len_im_N (f : N.Arr) :
    len f.im = (1 / 2 : ℝ) * (Module.finrank KB (LinearMap.range (arrLin f)) : ℝ) := by
  change chargeN.eval f.im = _
  unfold chargeN; rw [Charge.ofFiber_eval (Arr.im_le_full f)]
  simp only [halfEval]
  congr 1
  have hslice : slice f.im f.tgt.down = LinearMap.range (arrLin f) := by
    change slice (f.map f.src.full) f.tgt.down = _
    rw [slice_map f le_rfl]
    have htop : slice f.src.full f.src.down = ⊤ := by
      ext v; simp only [slice, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_ofPred_eq, Submodule.mem_top, iff_true]
      exact fun m hm => mkEl_apply_ne hm v
    rw [htop, Submodule.map_top]
  rw [hslice]

instance instHalfProductLengthN : Conjectures.Cuts.WordGridUPT.UPP.HalfProductLength N where
  rk_one := by change Ob.rk (C := N) (ULift.up 1) = 1 / 2; rw [rk_N]; norm_num
  rk_mul x y := by
    change Ob.rk (C := N) (ULift.up (x.down * y.down)) = 2 * x.rk * y.rk
    rw [rk_N, rk_N, rk_N]; push_cast; ring
  len_mul_im f g := by
    change len (kronArr f g).im = 2 * len f.im * len g.im
    rw [len_im_N, len_im_N, len_im_N, finrank_range_kron]
    push_cast; ring

end Conjectures.Cuts.WordGridCounter
