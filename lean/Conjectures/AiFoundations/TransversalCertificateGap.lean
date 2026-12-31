import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Combinatorics.SetFamily.DualVC
import Conjectures.AiFoundations.TransversalCertificateGap.PartA

section
namespace PairWitness
open Finset
noncomputable section

variable {q : ℕ}

private lemma s_le (hq : 0 < q) : 4*(q+1) ≤ 2^(3*q) := by
  calc
    _ ≤ 2^2*2^q := Nat.mul_le_mul_left 4 Nat.lt_two_pow_self
    _ = 2^(2+q) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private lemma space (hq : 0 < q) :
    let N := 2^(64*q)
    let s := 4*(q+1)
    let p := 2^(96*q)
    2^(s+1)*(s^2*(N+p*(s*(q+1))^2)) ≤ N^2 := by
  let N := 2^(64*q)
  let s := 4*(q+1)
  let p := 2^(96*q)
  have a : s*(q+1) ≤ 2^(4*q) := by
    rw [show 4*q = 3*q+q by omega,pow_add]
    exact Nat.mul_le_mul (s_le hq) Nat.lt_two_pow_self
  have b : p*(s*(q+1))^2 ≤ 2^(104*q) := by
    apply (Nat.mul_le_mul_left p (Nat.pow_le_pow_left a 2)).trans
    unfold p
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have c : N+p*(s*(q+1))^2 ≤ 2^(105*q) := by
    have d : N ≤ 2^(104*q) := Nat.pow_le_pow_right (by decide) (by omega)
    apply (Nat.add_le_add d b).trans
    rw [← mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have d := Nat.mul_le_mul (Nat.pow_le_pow_left (s_le hq) 2) c
  apply (Nat.mul_le_mul_left (2^(s+1)) d).trans
  unfold s
  rw [← pow_mul,← pow_add,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma catalog (hq : 0 < q) :
    let N := 2^(64*q)
    (N+1)^(q*(N+1)) < 2^(2^(86*q)) := by
  let N := 2^(64*q)
  have next : N+1 ≤ 2^(64*q+1) := by
    rw [pow_succ]
    have pos : 0 < N := Nat.pow_pos (by decide)
    unfold N at *
    omega
  have small : 64*q+1 ≤ 2^(7*q) := by
    calc
      _ ≤ 2^6*(q+1) := by omega
      _ ≤ 2^6*2^q := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have exp : (64*q+1)*(q*(N+1)) < 2^(86*q) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul small (Nat.mul_le_mul Nat.lt_two_pow_self.le next))
    rw [← pow_add,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  apply lt_of_le_of_lt (Nat.pow_le_pow_left next (q*(N+1)))
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) exp

theorem sharp (hq : 0 < q) :
    ∃ m ≤ 2^(96*q), ∃ E : Fin m → Finset (Fin (2^(64*q))),
      (∀ i, (E i).card = 4*(q+1)) ∧ Thin E ∧ primal E ≤ 2 ∧ dual E ≤ 2 ∧
      ∀ R F, R.card ≤ q → (∀ x, (F x).card ≤ q) → ¬Correct E R F := by
  let N := 2^(64*q)
  let X := Fin N
  let s := 4*(q+1)
  let t := 2^(86*q)
  let p := 2^(96*q)
  have pos : 0 < N := Nat.pow_pos (by decide)
  let : Nonempty X := ⟨⟨0,pos⟩⟩
  have room : 4*q ≤ Fintype.card X := by
    rw [Fintype.card_fin]
    exact (show 4*q ≤ 4*(q+1) by omega).trans ((s_le hq).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have iters : 2^(s+1)*t ≤ p := by
    unfold t p s
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨m,mp,E,ok,bad⟩ := no_unary (p:=p) (s:=s) le_rfl room
    (by rw [Fintype.card_fin]; exact space hq) iters (by rw [Fintype.card_fin]; exact catalog hq)
  exact ⟨m,mp,E,ok.2,ok.1,ok.1.bounds.1,ok.1.bounds.2,bad⟩

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section
variable {I X : Type*} {d : ℕ}

lemma fires_mono (R : Finset X) (L : X → X → Finset X) {B A : Finset X} (sub : B ⊆ A) :
    fires R L B ⊆ fires R L A := by
  intro z hz
  rcases mem_union.mp hz with h|h
  · exact header L A h
  obtain ⟨x,hx,p⟩ := mem_biUnion.mp h
  obtain ⟨y,hy,q⟩ := mem_biUnion.mp p
  exact emit R ⟨x,sub hx,y,sub hy,q⟩

lemma two_support (R : Finset X) (L : X → X → Finset X) {B : Finset X} {z : X}
    (hz : z ∈ fires R L B) : ∃ A ⊆ B, A.card ≤ 2 ∧ z ∈ fires R L A := by
  rcases mem_union.mp hz with h|h
  · exact ⟨∅,empty_subset _,by simp,header L _ h⟩
  obtain ⟨x,hx,p⟩ := mem_biUnion.mp h
  obtain ⟨y,hy,q⟩ := mem_biUnion.mp p
  refine ⟨{x,y},?_,(card_insert_le _ _).trans (by simp),?_⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl|eq
    · exact hx
    · rw [mem_singleton.mp eq]; exact hy
  exact emit R ⟨x,mem_insert_self _ _,y,mem_insert_of_mem (mem_singleton_self _),q⟩

variable [Fintype X] [Fintype I] (E : I → Finset X)

lemma primal_image : primal E = (univ.image E).vcDim := by
  have eq : traces (fun i x => x ∈ E i) id = univ.image E := by
    ext S
    have h (i : I) : (marks fun x => id x ∈ E i) = E i := by ext x; simp
    simp only [mem_traces,h,mem_image,mem_univ,true_and]
  unfold primal dim
  rw [eq]

private lemma dim_eval {Z : Type*} [Fintype Z] [DecidableEq Z] (R : X → Z → Prop) :
    dim R = (traces R id).vcDim :=
  congrArg (fun f : DecidableEq Z => @Finset.vcDim Z f (traces R id)) (Subsingleton.elim _ _)

lemma indexed_dual (h : primal E ≤ d) : dual E ≤ 2^(d+1)-1 := by
  let A := univ.image E
  let R (x : X) (S : Finset X) := S ∈ A ∧ x ∈ S
  have f (i : I) : E i ∈ A := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have rel : (fun x i => R (id x) (E i)) = fun x i => x ∈ E i := by
    funext x i
    simp only [id_eq,R,f,true_and]
  have eq : traces R id = A.dualFamily univ := by
    have h' (x : X) : (marks fun S => R x (id S)) = A.filter fun S => x ∈ S := by
      ext S
      simp [R]
    ext S
    simp only [mem_traces,h',mem_dualFamily,mem_univ,true_and]
  have t := dim_pull R id E
  rw [rel] at t
  apply t.trans
  rw [dim_eval,eq]
  rw [primal_image] at h
  exact vcDim_dualFamily_le _ _ h

theorem first_error [LinearOrder I] (hd : primal E ≤ d) :
    ∃ P : Finset X → Finset X, Monotone P ∧
      (∀ B z, z ∈ P B → ∃ A ⊆ B, A.card ≤ 2 ∧ z ∈ P A) ∧
      (∀ B, (P B).card ≤ 2^35*(d+1)*(2^(d+1))^2*(1+B.card^2)) ∧
      ∀ B i, Before E B i → ¬Meets B (E i) → ¬Meets (P B) (E i) → E i = ∅ := by
  cases isEmpty_or_nonempty X with
  | inl empty =>
    refine ⟨fun _ => ∅,fun _ _ _ => le_rfl,fun _ _ h => (notMem_empty _ h).elim,
      fun _ => by simp,fun _ i _ _ _ => ?_⟩
    exact not_nonempty_iff_eq_empty.mp (fun ⟨x,_⟩ => isEmptyElim x)
  | inr ok =>
    let J := {i : I // (E i).Nonempty}
    let F (i : J) := E i.val
    have d1 : primal F ≤ d :=
      (dim_pull (fun i x => x ∈ E i) (fun i : J => i.val) id).trans hd
    have d2 := indexed_dual F d1
    obtain ⟨R,L,hits,bound⟩ := quadratic F (fun i => i.property)
    refine ⟨fires R L,fun _ _ sub => fires_mono R L sub,fun _ _ => two_support R L,fun B => ?_,?_⟩
    · have p : 0 < 2^(d+1) := Nat.pow_pos (by decide)
      have t : dual F+1 ≤ 2^(d+1) := by omega
      exact (bound B).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right d1 _)) (Nat.pow_le_pow_left t _)))
    intro B i before _ fail
    apply not_nonempty_iff_eq_empty.mp
    intro hi
    exact fail (hits B ⟨i,hi⟩ fun j hj => before j.val hj)

end
end PairWitness
end

section
namespace PairWitness
open Finset
open scoped Classical
noncomputable section

variable {I X : Type*} [Fintype I] [Fintype X] (E : I → Finset X)

lemma four_cases {x y : X} (ne : x ≠ y)
    (all : ∀ p q : Prop, ∃ i, (x ∈ E i ↔ p) ∧ (y ∈ E i ↔ q)) : 2 ≤ primal E := by
  have sh : (univ.image E).Shatters {x,y} := by
    intro T sub
    obtain ⟨i,hx,hy⟩ := all (x ∈ T) (y ∈ T)
    refine ⟨E i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,?_⟩
    ext u
    by_cases h : u ∈ ({x,y} : Finset X)
    · rw [mem_inter,and_iff_right h]
      rcases mem_insert.mp h with rfl|p
      · exact hx
      rw [mem_singleton.mp p]
      exact hy
    · exact iff_of_false (fun e => h (mem_inter.mp e).1) (fun e => h (sub e))
  rw [primal_image,← card_pair ne]
  exact sh.card_le_vcDim

def pair_hits := ∃ x y, ∀ i, x ∈ E i ∨ y ∈ E i

def column (x : X) := marks fun i => x ∈ E i

omit [Fintype X] in
lemma mem_column {i : I} {x : X} : i ∈ column E x ↔ x ∈ E i := mem_marks

lemma dominant (hd : primal E ≤ 1) (hard : ¬pair_hits E)
    {i : I} (hi : (E i).Nonempty) :
    ∃ x ∈ E i, ∀ j, Meets (E i) (E j) → x ∈ E j := by
  obtain ⟨x,hx,best⟩ := exists_max_image (E i) (fun z => (column E z).card) hi
  refine ⟨x,hx,?_⟩
  rintro j ⟨y,hy,yj⟩
  by_contra xj
  have ne : x ≠ y := fun eq => xj (eq ▸ yj)
  have part : ¬column E x ⊆ column E y := by
    intro sub
    have eq := eq_of_subset_of_card_le sub (best y hy)
    apply xj
    apply (mem_column E).mp
    rw [eq]
    exact (mem_column E).mpr yj
  obtain ⟨t,ht,nt⟩ := not_subset.mp part
  have xt := (mem_column E).mp ht
  have yt : y ∉ E t := fun h => nt ((mem_column E).mpr h)
  have zero : ∃ r, x ∉ E r ∧ y ∉ E r := by
    by_contra! no
    exact hard ⟨x,y,fun r => or_iff_not_imp_left.mpr (no r)⟩
  obtain ⟨r,xr,yr⟩ := zero
  have lower : 2 ≤ primal E := by
    apply four_cases E ne
    intro p q
    by_cases hp : p <;> by_cases hq : q
    · exact ⟨i,iff_of_true hx hp,iff_of_true hy hq⟩
    · exact ⟨t,iff_of_true xt hp,iff_of_false yt hq⟩
    · exact ⟨j,iff_of_false xj hp,iff_of_true yj hq⟩
    · exact ⟨r,iff_of_false xr hp,iff_of_false yr hq⟩
  omega

variable [LinearOrder I]

omit [Fintype X] [Fintype I] in
private lemma cheap (base extra : X) (t : I) (first : ∀ i, t ≤ i) (start : base ∈ E t)
    (both : ∀ i, base ∈ E i ∨ extra ∈ E i) :
    Correct E {base} (fun _ => {extra}) := by
  intro B i before _
  by_cases h : base ∈ E i
  · exact ⟨base,mem_union_left _ (mem_singleton_self _),h⟩
  have lt := lt_of_le_of_ne (first i) (fun eq => h (eq ▸ start))
  obtain ⟨x,hx,_⟩ := before t lt
  exact ⟨extra,mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_singleton_self _⟩),
    (both i).resolve_left h⟩

omit [Fintype X] in
theorem by_component (inh : ∀ i, (E i).Nonempty) (w : I → X)
    (dom : ∀ i j, Meets (E i) (E j) → w i ∈ E j) :
    ∃ R L, R.card ≤ 1 ∧ (∀ x, (L x).card ≤ 1) ∧ Correct E R L := by
  let A := univ.filter fun j => ∀ k < j, ¬Meets (E j) (E k)
  let head := A.filter fun j => ∀ k ∈ A, j ≤ k
  let follow (x : X) := A.filter fun j =>
    ∃ k ∈ A, k < j ∧ x ∈ E k ∧ ∀ i ∈ A, i < j → i ≤ k
  have sep (i : I) (hi : i ∈ A) (j : I) (hj : j ∈ A) (x : X)
      (xi : x ∈ E i) (xj : x ∈ E j) : i = j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · exact ((mem_filter.mp hj).2 i lt ⟨x,xj,xi⟩).elim
    · exact eq
    exact ((mem_filter.mp hi).2 j gt ⟨x,xi,xj⟩).elim
  refine ⟨head.image w,fun x => (follow x).image w,card_image_le.trans ?_,
    fun x => card_image_le.trans ?_,?_⟩
  · apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨ai,u⟩ := mem_filter.mp hi
    obtain ⟨aj,v⟩ := mem_filter.mp hj
    exact le_antisymm (u _ aj) (v _ ai)
  · apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨ai,k,hk,ki,xk,p⟩ := mem_filter.mp hi
    obtain ⟨aj,l,hl,lj,xl,q⟩ := mem_filter.mp hj
    have eq := sep k hk l hl x xk xl
    subst l
    exact le_antisymm (le_of_not_gt (fun gt => lj.not_ge (p j aj gt)))
      (le_of_not_gt (fun gt => ki.not_ge (q i ai gt)))
  intro B i before _
  let J := univ.filter fun j => Meets (E j) (E i)
  obtain ⟨z,hz⟩ := inh i
  have ii : i ∈ J := mem_filter.mpr ⟨mem_univ _,z,hz,hz⟩
  let j := J.min' ⟨i,ii⟩
  have ji : j ≤ i := min'_le J i ii
  have hit : w j ∈ E i := dom _ _ (mem_filter.mp (J.min'_mem ⟨i,ii⟩)).2
  have aj : j ∈ A := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun k lt link => ?_⟩
    have kj : k ∈ J := mem_filter.mpr ⟨mem_univ _,w j,dom _ _ link,hit⟩
    exact lt.not_ge (min'_le J k kj)
  refine ⟨w j,?_,hit⟩
  let P := A.filter (fun k => k < j)
  by_cases ne : P.Nonempty
  · let k := P.max' ne
    have hk : k ∈ P := P.max'_mem ne
    obtain ⟨ak,lt⟩ := mem_filter.mp hk
    obtain ⟨x,hx,xk⟩ := before k (lt_of_lt_of_le lt ji)
    have fj : j ∈ follow x := mem_filter.mpr ⟨aj,k,ak,lt,xk,fun l al lj =>
      le_max' P l (mem_filter.mpr ⟨al,lj⟩)⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨j,fj,rfl⟩⟩)
  · have hj : j ∈ head := mem_filter.mpr ⟨aj,fun k hk => le_of_not_gt fun lt =>
      ne ⟨k,mem_filter.mpr ⟨hk,lt⟩⟩⟩
    exact mem_union_left _ (mem_image.mpr ⟨j,hj,rfl⟩)

theorem dimension_one (inh : ∀ i, (E i).Nonempty) (hd : primal E ≤ 1) :
    ∃ R L, R.card ≤ 1 ∧ (∀ x, (L x).card ≤ 1) ∧ Correct E R L := by
  cases isEmpty_or_nonempty I with
  | inl emp =>
    exact ⟨∅,fun _ => ∅,by simp,fun _ => by simp,fun _ i => isEmptyElim i⟩
  | inr non =>
    by_cases small : pair_hits E
    · obtain ⟨x,y,both⟩ := small
      let t := (univ : Finset I).min' univ_nonempty
      have least (i : I) : t ≤ i := min'_le univ i (mem_univ _)
      rcases both t with h|h
      · exact ⟨{x},fun _ => {y},by simp,fun _ => by simp,cheap E _ _ _ least h both⟩
      exact ⟨{y},fun _ => {x},by simp,fun _ => by simp,
        cheap E _ _ _ least h (fun i => (both i).symm)⟩
    · choose w _ dom using fun i => dominant E hd small (inh i)
      exact by_component E inh w dom

end
end PairWitness
end

section
namespace SmallWitness
open Finset PairWitness
open scoped Classical
noncomputable section

variable {X I : Type*} [Fintype X] [Fintype I]
variable (E : I → Finset X) {d : ℕ}

theorem thin_primal (few : ∀ i j, i ≠ j → (E i ∩ E j).card < d) : primal E ≤ d := by
  rw [primal_image]
  unfold vcDim
  apply Finset.sup_le_iff.mpr
  intro S hs
  by_contra! more
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have sh := mem_shatterer.mp hs
  obtain ⟨A,ha,sub⟩ := sh.exists_superset
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨B,hb,cut⟩ := sh (erase_subset x S)
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  have ne : i ≠ j := by
    rintro rfl
    have q := mem_inter.mpr ⟨hx,sub hx⟩
    exact notMem_erase x S (cut ▸ q)
  have bd := few i j ne
  have lt : S.card-1 ≤ (E i ∩ E j).card := by
    rw [← card_erase_of_mem hx,← cut]
    exact card_le_card (inter_subset_inter sub (Subset.refl _))
  omega

theorem thin_dual {b : ℕ} (hb : 0 < b) (lim : d ≤ 2^(b-1))
    (few : ∀ i j, i ≠ j → (E i ∩ E j).card < d) : dual E ≤ b := by
  unfold dual dim vcDim
  apply Finset.sup_le_iff.mpr
  intro S hs
  by_contra! more
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < S.card by omega)
  have pair : ({i,j} : Finset I) ⊆ S := by
    intro z hz
    rcases mem_insert.mp hz with rfl|k
    · exact hi
    · exact (mem_singleton.mp k).symm ▸ hj
  let U := S \ {i,j}
  have su : U ⊆ S := sdiff_subset
  let V (x : X) := U.filter fun z => x ∈ E z
  have sub : U.powerset ⊆ (E i ∩ E j).image V := by
    intro T ht
    have h := mem_powerset.mp ht
    obtain ⟨A,ha,cut⟩ := (mem_shatterer.mp hs) (union_subset pair (h.trans su))
    obtain ⟨x,rfl⟩ := mem_traces.mp ha
    have read (z : I) (hz : z ∈ S) : x ∈ E z ↔ z = i ∨ z = j ∨ z ∈ T := by
      have u := congrArg (fun W => z ∈ W) cut
      simpa [hz,or_assoc] using u
    refine mem_image.mpr ⟨x,mem_inter.mpr ⟨(read _ hi).mpr (.inl rfl),
      (read _ hj).mpr (.inr (.inl rfl))⟩,?_⟩
    ext z
    simp only [V,mem_filter]
    constructor
    · rintro ⟨hz,hx⟩
      have out := (mem_sdiff.mp hz).2
      rcases (read z (su hz)).mp hx with rfl|rfl|q
      · exact (out (mem_insert_self _ _)).elim
      · exact (out (mem_insert_of_mem (mem_singleton_self _))).elim
      · exact q
    · exact fun q => ⟨h q,(read z (su (h q))).mpr (.inr (.inr q))⟩
  have high := (card_le_card sub).trans card_image_le
  rw [card_powerset,show U.card=S.card-2 by unfold U; rw [card_sdiff_of_subset pair,card_pair ne]] at high
  exact (few i j ne).not_ge (lim.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans high))

end
end SmallWitness
end

section
namespace SmallWitness
open Finset PairWitness
open scoped Classical
noncomputable section

variable {p t j k d m h : ℕ} {S : Finset (Entry t j p)}

lemma low_column (ht : 0 < t) (T : Finset ↥S) (bound : T.card*j ≤ t*(k-p)) :
    ∃ i, (T.filter (fun a => i ∈ a.val.1.val)).card ≤ k-p := by
  let : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  let L (i : Fin t) := (T.filter (fun a => i ∈ a.val.1.val)).card
  have eq : ∑ i, L i = T.card*j := by
    unfold L
    simp only [card_filter]
    rw [sum_comm]
    have u (a : ↥S) : (∑ i, if i ∈ a.val.1.val then 1 else 0) = j := by
      rw [← card_filter]
      simpa using holes_size a.val.1
    simp only [u,sum_const,nsmul_eq_mul,Nat.cast_id]
  have cap : ∑ i, L i ≤ ∑ _ : Fin t, (k-p) := by
    rw [eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    exact bound
  obtain ⟨i,_,ok⟩ := exists_le_of_sum_le univ_nonempty cap
  exact ⟨i,ok⟩

theorem small_easy (hj : j < t) (pk : p ≤ k) (T : Finset ↥S) (bound : T.card*j ≤ t*(k-p)) :
    ¬Obstruction (fun a : ↥S => row a.val) k T := by
  obtain ⟨i,lo⟩ := low_column (by omega) T bound
  have live (a : ↥S) : (row a.val).Nonempty := by
    rw [← card_pos,row_size]; omega
  choose f good using live
  let W := T.filter (fun a => i ∈ a.val.1.val)
  let V := (univ.image (Prod.mk i : Fin p → Sites t p)) ∪ W.image f
  have size : V.card ≤ k := by
    have u : (univ.image (Prod.mk i : Fin p → Sites t p)).card ≤ p := card_image_le.trans (card_fin _).le
    have v : (W.image f).card ≤ k-p := card_image_le.trans lo
    exact (card_union_le _ _).trans ((Nat.add_le_add u v).trans (by omega))
  intro bad
  obtain ⟨a,ha,no⟩ := bad V size
  apply no
  by_cases out : i ∈ a.val.1.val
  · exact ⟨_,mem_union_right _ (mem_image_of_mem f (mem_filter.mpr ⟨ha,out⟩)),good a⟩
  exact ⟨(i,a.val.2 i),mem_union_left _ (mem_image_of_mem _ (mem_univ _)),by simp [row,out]⟩

theorem lower (hp : 0 < p) (hd : 0 < d) (hj : j < t) (pk : p ≤ k)
    (cost : 2*(j*k) ≤ (2*j+1)*p) (room : 2*penalty j*(m*t^d) ≤ p^d)
    (time : holes_fees t j*h ≤ m) (fit : (t*p)^(j*k) < 2^h) :
    ∃ (I : Type) (_fin : Fintype I) (E : I → Finset (Sites t p)),
      Fintype.card I ≤ m ∧ (∀ i, (E i).card = t-j) ∧
      (∀ i j, i ≠ j → (E i ∩ E j).card < d) ∧
      primal E ≤ d ∧ dual E ≤ d ∧ ¬Hit E (j*k) ∧
      ∀ T, Obstruction E k T → t*(k-p) < T.card*j := by
  obtain ⟨S,sep,bnd,no⟩ := obstruct hp hj cost room time fit
  let E (a : ↥S) := row a.val
  have overlap (a b : ↥S) (ne : a ≠ b) : (E a ∩ E b).card < d :=
    sep a.val a.property b.val b.property (fun h => ne (Subtype.ext h))
  have v : primal E ≤ d ∧ dual E ≤ d := by
    have lim : d ≤ 2^(d-1) := by
      have := Nat.lt_two_pow_self (n:=d-1)
      omega
    constructor
    · apply thin_primal E
      intro a b ne
      refine lt_of_le_of_lt (card_le_card ?_) (overlap a b ne)
      intro x hx
      simpa only [mem_inter] using hx
    · apply thin_dual E hd lim
      intro a b ne
      refine lt_of_le_of_lt (card_le_card ?_) (overlap a b ne)
      intro x hx
      simpa only [mem_inter] using hx
  refine ⟨↥S,inferInstance,E,by simpa using bnd,fun a => row_size a.val,overlap,
    v.1,v.2,no,?_⟩
  intro T bad
  exact lt_of_not_ge fun short => small_easy hj pk T short bad

end
end SmallWitness
end

section
namespace SmallWitness
open Finset PairWitness
open scoped Classical
noncomputable section

variable {j d A B n : ℕ}

def exponentCost (A B j : ℕ) :=
  (2*penalty j)^2 * ((A+B+2*j)*(j*(2*j+1))+1)

def steps (A B j n : ℕ) := ((A+B)*n+2*j)*(j*((2*j+1)*2^(A*n)))+1

lemma square_two (hn : 4 ≤ n) : n*n ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith only [hn,ih]

lemma steps_fit :
    (2^(B*n)*(2*j*2^(A*n)))^(j*((2*j+1)*2^(A*n))) < 2^(steps A B j n) := by
  have lower : 2^(B*n)*(2*j*2^(A*n)) ≤ 2^((A+B)*n+2*j) := by
    rw [add_mul,pow_add,pow_add]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=2*j)).le)).trans
    exact le_of_eq (by ring)
  unfold steps
  rw [pow_succ,pow_mul 2 ((A+B)*n+2*j)]
  apply lt_of_le_of_lt (Nat.pow_le_pow_left lower _)
  rw [mul_two]
  exact Nat.lt_add_of_pos_right (by positivity)

lemma steps_bound (hn : 0 < n) :
    steps A B j n ≤ ((A+B+2*j)*(j*(2*j+1))+1)*n*2^(A*n) := by
  have v : (A+B)*n+2*j ≤ (A+B+2*j)*n := by
    rw [add_mul (A+B)]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hn) _
  have p : 1 ≤ n*2^(A*n) := Nat.mul_pos hn (Nat.pow_pos (by decide))
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ v) p).trans_eq (by ring)

lemma space_powers (hj : 0 < j) (hn : 4 ≤ n) (cost : exponentCost A B j ≤ n)
    (gap : A+B*(j+d)+1 ≤ A*d) :
    2*penalty j*((holes_fees (2^(B*n)) j*steps A B j n)*(2^(B*n))^d)
      ≤ (2*j*2^(A*n))^d := by
  have unit : exponentCost A B j*n ≤ 2^n := (Nat.mul_le_mul_right _ cost).trans (square_two hn)
  have cap : 2^n*2^(A*n)*(2^(B*n))^(j+d) ≤ (2^(A*n))^d := by
    rw [← pow_add,← pow_mul,← pow_add,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    exact (le_of_eq (by ring : n+A*n+B*n*(j+d) = (A+B*(j+d)+1)*n)).trans
      ((Nat.mul_le_mul_right _ gap).trans_eq (by ring))
  apply le_trans _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left (2^(A*n)) (show 0 < 2*j by omega)) d)
  apply le_trans _ cap
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ unit))
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (steps_bound (A:=A) (B:=B) (j:=j) (n:=n) (by omega)))))
  unfold holes_fees exponentCost
  rw [pow_add _ j d]
  exact le_of_eq (by ring)

theorem sequence (hd : 2 ≤ d) (hj : 0 < j) (hb : 0 < B)
    (gap : A+B*(j+d)+1 ≤ A*d) (hn : 4 ≤ n) (jn : j ≤ n)
    (cost : exponentCost A B j ≤ n) :
    ∃ (I : Type) (_fin : Fintype I)
      (E : I → Finset (Sites (2^(B*n)) (2*j*2^(A*n)))),
      (∀ i, (E i).card = 2^(B*n)-j) ∧
      (∀ i l, i ≠ l → (E i ∩ E l).card < d) ∧
      primal E ≤ d ∧ dual E ≤ d ∧ ¬Hit E (j*((2*j+1)*2^(A*n))) ∧
      ∀ T, Obstruction E ((2*j+1)*2^(A*n)) T → 2^((A+B)*n) < T.card*j := by
  have large : j < 2^(B*n) :=
    lt_of_le_of_lt (jn.trans (Nat.le_mul_of_pos_left _ hb)) Nat.lt_two_pow_self
  have pk : 2*j*2^(A*n) ≤ (2*j+1)*2^(A*n) := Nat.mul_le_mul_right _ (by omega)
  have price : 2*(j*((2*j+1)*2^(A*n))) ≤ (2*j+1)*(2*j*2^(A*n)) := le_of_eq (by ring)
  obtain ⟨I,inst,E,_,len,thin,v,w,no,cost'⟩ :=
    lower (by positivity) (show 0 < d by omega) large pk price
      (space_powers hj hn cost gap) le_rfl steps_fit
  refine ⟨I,inst,E,len,thin,v,w,no,fun T bad => ?_⟩
  have h := cost' T bad
  rw [add_mul,one_mul,Nat.add_sub_cancel_left,← pow_add,add_comm] at h
  rw [add_mul]
  exact h

theorem no_linear (hd : 2 ≤ d) (hj : 0 < j) (C L : ℕ) :
    ∃ (k : ℕ) (_ : L < k) (X I : Type) (_x : Fintype X) (_fin : Fintype I)
      (E : I → Finset X), primal E ≤ d ∧ dual E ≤ d ∧ ¬Hit E (j*k) ∧
      ∀ T, Obstruction E k T → C*k < T.card := by
  let A := j+d+1
  let n := 4+j+L+C*(2*j+1)*j+exponentCost A 1 j
  have hn : 4 ≤ n := by unfold n; omega
  have gap : A+1*(j+d)+1 ≤ A*d := by
    rw [one_mul,show A+(j+d)+1=A*2 by unfold A; omega]
    exact Nat.mul_le_mul_left _ hd
  obtain ⟨I,inst,E,_,_,vc,du,no,fee⟩ :=
    sequence hd hj (by decide : 0 < 1) gap hn (by unfold n; omega) (by unfold n; omega)
  have ap : 0 < A := by unfold A; omega
  have far : L < (2*j+1)*2^(A*n) := calc
    _ ≤ n := by unfold n; omega
    _ ≤ A*n := Nat.le_mul_of_pos_left _ ap
    _ < 2^(A*n) := Nat.lt_two_pow_self
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨_,far,_,I,inferInstance,inst,E,vc,du,no,fun T h => ?_⟩
  have eq := fee T h
  rw [add_mul,one_mul,pow_add] at eq
  by_contra! low
  have c : C*(2*j+1)*j ≤ 2^n := (show C*(2*j+1)*j ≤ n by unfold n; omega).trans Nat.lt_two_pow_self.le
  apply eq.not_ge
  apply (Nat.mul_le_mul_right j low).trans
  rw [show C*((2*j+1)*2^(A*n))*j=2^(A*n)*(C*(2*j+1)*j) by ring]
  exact Nat.mul_le_mul_left _ c

end
end SmallWitness
end

theorem Conjectures.AiFoundations.TransversalCertificateGap :
  (by
  classical
  exact let dim := fun (I X : Type) [Fintype I] [Fintype X] (H : I → X → Prop) =>
      (Finset.univ.image (fun i => Finset.univ.filter (H i))).vcDim
    let hits := fun (X : Type) (V A : Finset X) => ∃ x ∈ V, x ∈ A
    let cover := fun (I X : Type) (E : I → Finset X) (b : ℕ) =>
      ∃ V : Finset X, V.card ≤ b ∧ ∀ i, hits X V (E i)
    let bad := fun (I X : Type) (E : I → Finset X) (k : ℕ) (S : Finset I) =>
      ∀ V : Finset X, V.card ≤ k → ∃ i ∈ S, ¬hits X V (E i)
    (∀ (I X : Type) [Fintype I] [Fintype X] [Nonempty X] (E : I → Finset X) (d e j k s : ℕ),
      dim I X (fun i x => x ∈ E i) ≤ d → dim X I (fun x i => x ∈ E i) ≤ e →
      2*d+1 ≤ j → 0 < k → 256*(j*(4*j*k))*(e*k+2)+1 ≤ 2^s → ¬cover I X E (j*k) →
      ∃ S : Finset I, S.card ≤ 32*(j*(4*j*k))*(4*(e*k*(2*s+2)+2)) ∧ bad I X E k S) ∧
    (∀ d j : ℕ, 2 ≤ d → 0 < j → ∀ C L : ℕ,
      ∃ (k : ℕ) (_ : L < k) (X I : Type) (_x : Fintype X) (_fin : Fintype I) (E : I → Finset X),
        dim I X (fun i x => x ∈ E i) ≤ d ∧ dim X I (fun x i => x ∈ E i) ≤ d ∧
        ¬cover I X E (j*k) ∧ ∀ T, bad I X E k T → C*k < T.card)) := by
  classical
  intro dim hits cover bad
  constructor
  · intro I X _ _ _ E d e j k s pr du h hk fit fail
    exact SmallWitness.quadratic E (s:=s) (d:=d) (e:=e) (j:=j) (k:=k) pr du h hk fit fail
  · intro d j hd hj C L
    exact SmallWitness.no_linear hd hj C L
