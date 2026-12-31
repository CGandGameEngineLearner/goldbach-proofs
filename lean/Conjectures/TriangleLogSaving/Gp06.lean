import Mathlib
import Conjectures.TriangleLogSaving.Gc07
open Finset
open scoped Classical
namespace TwoShifts

private theorem castmem {x : ℤ} {S : Finset ℕ} :
    x ∈ (S >>= (fun i => pure (i:ℤ))) ↔ ∃ a ∈ S, (a:ℤ) = x := by
  let _ : DecidableEq ℤ := fun a b => Classical.propDecidable (a = b)
  change x ∈ S.sup (fun w : ℕ => {(w:ℤ)}) ↔ _
  rw [Finset.sup_eq_biUnion, Finset.mem_biUnion]
  simp only [mem_singleton,eq_comm]

private theorem castimage {x : ℤ} {S : Finset ℕ} (h : x ∈ S.image (fun a => (a:ℤ))) :
    ∃ a ∈ S, (a:ℤ) = x := by
  obtain ⟨y,hy,e⟩ := mem_image.mp h
  exact e ▸ (castmem (x:=y) (S:=S)).mp hy

private theorem member {x : ℕ} {S : Finset ℕ} (h : x ∈ S) :
    (x:ℤ) ∈ S.image (fun a => (a:ℤ)) :=
  mem_image.mpr ⟨(x:ℤ),castmem.mpr ⟨x,h,rfl⟩,rfl⟩

private theorem rough {n p : ℕ} (hn : 16 ≤ Real.log n) (h : n ≤ 4*p) (hp : p.Prime) :
    Real.sqrt (Real.log n) < Real.log p.minFac := by
  rw [hp.minFac_eq]
  have hn' : 0 < (n:ℝ) := by
    by_contra! h0
    have hn0 := le_antisymm h0 (Nat.cast_nonneg n)
    rw [hn0, Real.log_zero] at hn
    norm_num at hn
  have hh : (n:ℝ) ≤ 4*p := by exact_mod_cast h
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have le := Real.log_le_log hn' hh
  rw [Real.log_mul (by norm_num) hp'.ne'] at le
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  linarith [Real.sq_sqrt (show 0 ≤ Real.log n by linarith),
    sq_nonneg (Real.sqrt (Real.log n)-2)]

end TwoShifts
open TwoShifts
set_option maxHeartbeats 1400000 in

theorem Conjectures.TriangleLogSaving.Gp06 : (open scoped Classical in
∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let R := B.filter fun x => n < x.minFac^3
let G := R ∩ A
let T := (R \ G).filter fun x => x.minFac^5 ≤ n^2
let U := ((R \ G) \ T).filter fun x => 4*x.minFac^2 ≤ n
let liftZ := fun C : Finset ℕ => C.image (fun i => (i:ℤ))
let V := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
∀ P Q : Finset ℕ, ∀ s : ℤ,
 (P.Nonempty ∧ P ⊆ A ∧ P ∪ Q ⊆ B ∧ Disjoint Q A ∧ s ≠ 0 ∧
 (∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ))) →
let E := V \ (A ∪ P ∪ Q)
let tr := fun j : ℤ => ∀ p ∈ liftZ P, p+j ∈ liftZ E
let shift := fun j : ℤ => (liftZ P).image fun p => p+j
let ok := fun (W : Finset ℕ) => W ⊆ E ∧ ∀ d ∈ Finset.Icc 1 n,
  (∑ x ∈ W, ((P.filter fun p => Nat.dist p x = d).card:ℤ)) =
  ∑ x ∈ W, ((Q.filter fun p => Nat.dist p x = d).card:ℤ)
∀ j k : ℤ, (j ≠ k ∧ j+k = s ∧ tr j ∧ tr k ∧ (∀ u : ℤ, tr u → u = j ∨ u = k) ∧
 (shift j ∩ shift k).card = 2) →
let F := (((shift j ∩ liftZ B).card:ℝ) + (shift k ∩ liftZ B).card)/2
(((U \ E).card:ℝ)*L^((4:ℝ)-ε) ≤ n) ∧
 (∀ W : Finset ℕ, ok W → (W ∩ B).card ≤ F →
  ((W ∩ U).card:ℝ)*L^((9:ℝ)/2-ε) ≤ n)) := by
  classical
  intro ε hε
  obtain ⟨N,hN⟩ := Conjectures.TriangleLogSaving.Gc07 1 2 0 (by decide) (by decide) ε hε
  obtain ⟨M,hM⟩ := Conjectures.TriangleLogSaving.Gc07 1 2 1 (by decide) (by decide) ε hε
  have grow : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀,hL⟩ := Filter.eventually_atTop.mp (grow.eventually_ge_atTop 16)
  refine ⟨max (max N M) N₀,?_⟩
  intro n hn hn' he L I A B R G T U liftZ V P Q s h E tr shift ok j k hj F
  obtain ⟨hp,ha,hb,hd,hs,heq⟩ := h
  obtain ⟨hne,_,hj,hk,_,_⟩ := hj
  have hl : 16 ≤ L := hL n (by omega)
  have hl0 : 0 ≤ L := by linarith
  let D : Finset ℤ := {j,k}
  have hd2 : D.card = 2 := card_pair hne
  let pattern := fun (J : Finset ℤ) (x : ℕ) =>
    (∀ a ∈ ({0} : Finset ℤ), ∃ p ∈ P, (x:ℤ)+a = (p:ℤ)) ∧
    (∀ a ∈ D, ∃ p ∈ E, (x:ℤ)+a = (p:ℤ)) ∧
    (∀ a ∈ J, ∃ p ∈ B, (x:ℤ)+a = (p:ℤ))
  let S := fun (J : Finset ℤ) =>
    @Finset.filter ℕ (pattern J) (fun _ => Classical.propDecidable _) (Icc 0 n)
  have mem (x : ℕ) (hx : x ∈ P) (J : Finset ℤ)
      (ht : ∀ a ∈ J, ∃ p ∈ B, (x:ℤ)+a = (p:ℤ)) : x ∈ S J := by
    have hxi := (mem_filter.mp (ha hx)).1
    refine (@Finset.mem_filter ℕ (pattern J) (fun _ => Classical.propDecidable _) (Icc 0 n) x).mpr
      ⟨mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp (mem_filter.mp hxi).1).2⟩,
      ?_,?_,ht⟩
    · intro a ha'
      rw [mem_singleton.mp ha',add_zero]
      exact ⟨x,hx,rfl⟩
    intro a ha'
    have htr : tr a := by
      rcases mem_insert.mp ha' with rfl|ho
      · exact hj
      rwa [mem_singleton.mp ho]
    obtain ⟨z,hz,ez⟩ := castimage (S:=E) (htr _ (TwoShifts.member hx))
    exact ⟨z,hz,ez.symm⟩
  have hu (x : ℕ) (hx : x ∈ U) : x ∈ B ∧ x ∉ A := by
    obtain ⟨hr,hg⟩ := mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hx).1).1
    exact ⟨(mem_filter.mp hr).1,fun e => hg (mem_inter.mpr ⟨hr,e⟩)⟩
  constructor
  · have ht : ((S ∅).card:ℝ)*L^((3:ℝ)*(1:ℕ)+(((2:ℕ):ℝ)+(0:ℕ))/2-ε) ≤ n :=
      hN n (by omega) hn' he P Q hp ha hb hd s hs heq {0} D ∅
        (card_singleton _) hd2 rfl (empty_subset _)
    norm_num at ht
    have sub : U \ E ⊆ Q := by
      intro x hx
      obtain ⟨hx,hout⟩ := mem_sdiff.mp hx
      obtain ⟨hxB,hxA⟩ := hu x hx
      obtain ⟨hI,hpx⟩ := mem_filter.mp hxB
      have hx2 := (mem_filter.mp hI).2.2
      have hv : x ∈ V := mem_filter.mpr ⟨hI,rough hl (by omega) hpx⟩
      by_contra hxQ
      apply hout
      refine mem_sdiff.mpr ⟨hv,?_⟩
      intro h'
      rcases mem_union.mp h' with h'|h'
      · exact (mem_union.mp h').elim hxA (fun h'' => hxA (ha h''))
      exact hxQ h'
    have subQ : Q ⊆ P.image (fun x : ℕ => ((x:ℤ)+s).toNat) := by
      intro q hq
      obtain ⟨x,hx,eq⟩ := (heq q).mpr ⟨q,hq,rfl⟩
      exact mem_image.mpr ⟨x,hx,by omega⟩
    have subP : P ⊆ S ∅ := fun x hx => mem x hx ∅ (by simp)
    have size := (card_le_card sub).trans ((card_le_card subQ).trans
      (card_image_le.trans (card_le_card subP)))
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast size)
      (Real.rpow_nonneg hl0 _)).trans ht
  intro W _ hW
  have bound (a : ℤ) (had : a ∈ D) :
      ((shift a ∩ liftZ B).card:ℝ) * L^((9:ℝ)/2-ε) ≤ n := by
    have ht : ((S {a}).card:ℝ)*L^((3:ℝ)*(1:ℕ)+(((2:ℕ):ℝ)+(1:ℕ))/2-ε) ≤ n :=
      hM n (by omega) hn' he P Q hp ha hb hd s hs heq {0} D {a}
        (card_singleton _) hd2 (card_singleton _) (singleton_subset_iff.mpr had)
    norm_num at ht
    have sub : shift a ∩ liftZ B ⊆ (S {a}).image (fun p : ℕ => (p:ℤ)+a) := by
      intro z hz
      obtain ⟨hz',hzb⟩ := mem_inter.mp hz
      obtain ⟨p,hp',rfl⟩ := mem_image.mp hz'
      obtain ⟨x,hx,rfl⟩ := castimage (S:=P) hp'
      obtain ⟨b,hbb,eb⟩ := castimage (S:=B) hzb
      refine mem_image.mpr ⟨x,mem x hx _ ?_,rfl⟩
      intro i hi
      rw [mem_singleton.mp hi]
      exact ⟨b,hbb,eb.symm⟩
    have size := (card_le_card sub).trans card_image_le
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast size)
      (Real.rpow_nonneg hl0 _)).trans ht
  have sub : W ∩ U ⊆ W ∩ B := fun x hx => mem_inter.mpr
    ⟨(mem_inter.mp hx).1,(hu x (mem_inter.mp hx).2).1⟩
  have le : ((W ∩ U).card:ℝ) ≤ F := le_trans (by exact_mod_cast card_le_card sub) hW
  apply (mul_le_mul_of_nonneg_right le (Real.rpow_nonneg hl0 _)).trans
  unfold F
  linarith only [bound j (mem_insert_self _ _),bound k (mem_insert_of_mem (mem_singleton_self _))]
