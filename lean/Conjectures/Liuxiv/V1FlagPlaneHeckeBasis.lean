import Mathlib
open Finset Module
namespace SesameFlags
abbrev V (k : Type) := Fin 3 → k
abbrev S (k : Type) [Field k] := Submodule k (V k)
abbrev F (k : Type) [Field k] := {p : S k × S k // finrank k p.1 = 1 ∧ finrank k p.2 = 2 ∧ p.1 ≤ p.2}
variable {k : Type} [Field k] [Fintype k]
lemma dim (k : Type) [Field k] : finrank k (V k) = 3 := by simp [V]
lemma countA (P : S k) (hP : finrank k P = 2) :
    Nat.card {x : F k // x.val.2 = P} = Nat.card k + 1 := by
  let E : {H : Submodule k P // finrank k H = 1} ≃ {x : F k // x.val.2 = P} :=
    { toFun := fun H => ⟨⟨(H.val.map P.subtype,P),
        (P.equivSubtypeMap H.val).finrank_eq.symm.trans H.property,hP,P.map_subtype_le H.val⟩,rfl⟩
      invFun := fun x => ⟨x.val.val.1.comap P.subtype,
        (Submodule.comapSubtypeEquivOfLe (show x.val.val.1 ≤ P from x.val.property.2.2.trans x.property.le)).finrank_eq.trans x.val.property.1⟩
      left_inv := fun H => Subtype.ext (Submodule.comap_map_eq_of_injective P.subtype_injective _)
      right_inv := by
        intro x
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext ((P.map_comap_subtype _).trans (inf_eq_right.mpr
          (x.val.property.2.2.trans x.property.le))) x.property.symm }
  exact (Nat.card_congr ((Projectivization.equivSubmodule k P).trans E)).symm.trans
    (Projectivization.card_of_finrank_two k P hP)

lemma mDim (L P : S k) (h : L ≤ P) :
    finrank k (P.map L.mkQ) + finrank k L = finrank k P := by
  have hh := (L.mkQ.comp P.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,Submodule.ker_mkQ,
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq] at hh
  exact hh

lemma countB (L : S k) (hL : finrank k L = 1) :
    Nat.card {x : F k // x.val.1 = L} = Nat.card k + 1 := by
  have dimQ : finrank k (V k ⧸ L) = 2 := by
    have := L.finrank_quotient_add_finrank
    rw [dim,hL] at this
    omega
  have leq (H : Submodule k (V k ⧸ L)) : L ≤ H.comap L.mkQ := by
    intro v hv
    rw [Submodule.mem_comap,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero L).mpr hv]
    exact H.zero_mem
  have rk (H : Submodule k (V k ⧸ L)) (h : finrank k H = 1) :
      finrank k (H.comap L.mkQ) = 2 := by
    have := mDim _ _ (leq H)
    rw [Submodule.map_comap_eq_of_surjective L.mkQ_surjective,h,hL] at this
    omega
  let E : {H : Submodule k (V k ⧸ L) // finrank k H = 1} ≃ {x : F k // x.val.1 = L} :=
    { toFun := fun H => ⟨⟨(L,H.val.comap L.mkQ),hL,rk _ H.property,leq _⟩,rfl⟩
      invFun := fun x => ⟨x.val.val.2.map L.mkQ,by
        have h := mDim L x.val.val.2 (x.property.ge.trans x.val.property.2.2)
        rw [x.val.property.2.1,hL] at h
        omega⟩
      left_inv := fun H => Subtype.ext (Submodule.map_comap_eq_of_surjective L.mkQ_surjective _)
      right_inv := by
        intro x
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext x.property.symm ((Submodule.comap_map_eq L.mkQ _).trans (by
          rw [L.ker_mkQ];exact sup_eq_left.mpr (x.property.ge.trans x.val.property.2.2))) }
  exact (Nat.card_congr ((Projectivization.equivSubmodule k (V k ⧸ L)).trans E)).symm.trans
    (Projectivization.card_of_finrank_two k _ dimQ)
lemma uniquePoint (P Q : S k) (hp : finrank k P = 2) (hq : finrank k Q = 2) (hne : P ≠ Q) :
    ∃! l : S k, finrank k l = 1 ∧ l ≤ P ∧ l ≤ Q := by
  have h := P.finrank_sup_add_finrank_inf_eq Q
  have h1 := (P ⊔ Q).finrank_le
  rw [dim] at h1
  have h2 := Submodule.finrank_lt_finrank_of_lt (show P < P ⊔ Q from
    lt_of_le_of_ne le_sup_left (fun e => hne (Submodule.eq_of_le_of_finrank_eq
      (show Q ≤ P by rw [e];exact le_sup_right) (hq.trans hp.symm)).symm))
  have hi : finrank k (P ⊓ Q : S k) = 1 := by omega
  exact ⟨P ⊓ Q,⟨hi,inf_le_left,inf_le_right⟩,fun l e =>
    Submodule.eq_of_le_of_finrank_eq (le_inf e.2.1 e.2.2) (e.1.trans hi.symm)⟩

lemma uniquePlane (P Q : S k) (hp : finrank k P = 1) (hq : finrank k Q = 1) (hne : P ≠ Q) :
    ∃! l : S k, finrank k l = 2 ∧ P ≤ l ∧ Q ≤ l := by
  have h := P.finrank_sup_add_finrank_inf_eq Q
  have h2 := Submodule.finrank_lt_finrank_of_lt (show P < P ⊔ Q from
    lt_of_le_of_ne le_sup_left (fun e => hne (Submodule.eq_of_le_of_finrank_eq
      (show Q ≤ P by rw [e];exact le_sup_right) (hq.trans hp.symm)).symm))
  have hi : finrank k (P ⊔ Q : S k) = 2 := by omega
  exact ⟨P ⊔ Q,⟨hi,le_sup_left,le_sup_right⟩,fun l e =>
    (Submodule.eq_of_le_of_finrank_eq (sup_le e.2.1 e.2.2) (hi.trans e.1.symm)).symm⟩

lemma dsum {Y : Type} [Fintype Y] (C : Y → Prop) [DecidablePred C] (h : ∃! x, C x) :
    (∑ x, if C x then (1 : ℤ) else 0) = 1 := by
  obtain ⟨x,hx,he⟩ := h
  rw [Finset.sum_eq_single x,if_pos hx]
  · exact fun y _ ne => if_neg (fun h => ne (he _ h))
  · simp

lemma clique {X Y : Type} [Fintype X] [DecidableEq X] [DecidableEq Y] (f : X → Y)
    (D : Matrix X X ℤ) (n : ℤ) (hc : ∀ x, (Nat.card {z // f z = f x} : ℤ) = n + 1)
    (hd : ∀ x y, (D+1) x y = if f x = f y then 1 else 0) :
    (D-n • (1 : Matrix X X ℤ))*(D+1) = 0 ∧ ∀ x, (∑ y, D x y) = n := by
  have row (x : X) : (∑ z, (D+1) x z) = n+1 := by
    rw [←hc x, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [hd,eq_comm]
  constructor
  · rw [sub_mul,Matrix.smul_mul,Matrix.one_mul,sub_eq_zero]
    ext x y
    rw [Matrix.mul_apply,Matrix.smul_apply,hd]
    have r := row x
    simp [Matrix.one_apply,Finset.sum_add_distrib] at r
    by_cases he : f x=f y
    · rw [ite_eq_left he,smul_eq_mul,mul_one,←show (∑ z, D x z)=n by omega]
      apply sum_congr rfl
      intro z _
      rw [hd]
      by_cases e : f z = f y
      · simp [e]
      have ne : f x ≠ f z := fun h => e (h.symm.trans he)
      have nx : x ≠ z := fun h => ne (congrArg f h)
      have h := hd x z
      simp [Matrix.one_apply,ne,nx] at h
      simp [h]
    · rw [ite_eq_right he,smul_zero]
      apply sum_eq_zero
      intro z _
      rw [hd]
      by_cases e : f z = f y
      · have ne : f x ≠ f z := fun h => he (h.trans e)
        have nx : x ≠ z := fun h => ne (congrArg f h)
        have h := hd x z
        simp [Matrix.one_apply,ne,nx] at h
        simp [h]
      · simp [e]
  · intro x
    have h := row x
    simp [Matrix.one_apply,Finset.sum_add_distrib] at h
    omega

lemma rowTimes {X : Type} [Fintype X] {A B : Matrix X X ℤ} {a b : ℤ}
    (f : ∀ x, ∑ y, A x y = a) (g : ∀ x, ∑ y, B x y = b) (x : X) : ∑ y,(A*B) x y = a*b := by
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  simp only [←Finset.mul_sum,g,←Finset.sum_mul,f]
end SesameFlags
open SesameFlags
set_option maxHeartbeats 4900000 in

theorem Conjectures.Liuxiv.V1FlagPlaneHeckeBasis : (∀ (k : Type) [Field k] [Fintype k],
  let V := Fin 3 → k
  let S := Submodule k V
  let F := {p : S × S // Module.finrank k p.1 = 1 ∧ Module.finrank k p.2 = 2 ∧ p.1 ≤ p.2}
  letI : DecidableEq S := Classical.typeDecidableEq _
  letI : DecidableEq F := Classical.typeDecidableEq _
  letI : Fintype F := Fintype.ofFinite _
  letI : DecidableLE S := Classical.decRel _
  let q : ℤ := Fintype.card k
  let A : Matrix F F ℤ := Matrix.of fun x y =>
    if x.val.2 = y.val.2 ∧ x.val.1 ≠ y.val.1 then 1 else 0
  let B : Matrix F F ℤ := Matrix.of fun x y =>
    if x.val.1 = y.val.1 ∧ x.val.2 ≠ y.val.2 then 1 else 0
  (A - q • (1 : Matrix F F ℤ)) * (A + 1) = 0 ∧
  (B - q • (1 : Matrix F F ℤ)) * (B + 1) = 0 ∧
  A * B * A = B * A * B ∧
  (∀ x y : F, (A * B * A) x y =
    if ¬ x.val.1 ≤ y.val.2 ∧ ¬ y.val.1 ≤ x.val.2 then 1 else 0) ∧
  LinearIndependent ℤ ![(1 : Matrix F F ℤ), A, B, A * B, B * A, A * B * A]) := by
  classical
  intro k _ _ V S F
  intro q A B
  letI : DecidableEq S := Classical.typeDecidableEq _
  letI : DecidableEq F := Classical.typeDecidableEq _
  letI : DecidableLE S := Classical.decRel _
  letI : Fintype F := Fintype.ofFinite _
  have ab (x y : F) : (A*B) x y =
      if y.val.1 ≤ x.val.2 ∧ x.val.1 ≠ y.val.1 ∧ x.val.2 ≠ y.val.2 then 1 else 0 := by
    rw [Matrix.mul_apply]
    by_cases h : y.val.1 ≤ x.val.2
    · let a : F := ⟨(y.val.1,x.val.2),y.property.1,x.property.2.1,h⟩
      rw [sum_eq_single a]
      · simp [A,B,a,h];split_ifs <;> tauto
      · intro z _ hz
        by_cases hz1 : z.val.1 = y.val.1
        · have hn : x.val.2 ≠ z.val.2 := fun e => hz (Subtype.ext (Prod.ext hz1 e.symm))
          simp [A,hn]
        · simp [B,hz1]
      · simp
    · rw [ite_eq_right (by tauto)]
      refine sum_eq_zero (fun z _ => ?_)
      by_cases hz1 : z.val.1 = y.val.1
      · have hn : x.val.2 ≠ z.val.2 := fun e => h (hz1.ge.trans (z.property.2.2.trans e.ge))
        simp [A,hn]
      · simp [B,hz1]
  have ba (x y : F) : (B*A) x y =
      if x.val.1 ≤ y.val.2 ∧ x.val.1 ≠ y.val.1 ∧ x.val.2 ≠ y.val.2 then 1 else 0 := by
    have ee : (B*A) x y = (A*B) y x := by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      refine sum_congr rfl ?_
      intro z _
      simp only [A,B,Matrix.of_apply]
      rw [mul_comm]
      simp [eq_comm]
    rw [ee,ab]
    simp [eq_comm]
  have aba (x y : F) : (A*B*A) x y =
      if ¬ x.val.1 ≤ y.val.2 ∧ ¬ y.val.1 ≤ x.val.2 then 1 else 0 := by
    rw [Matrix.mul_apply]
    by_cases h : x.val.2 = y.val.2
    · have he := x.property.2.2.trans h.le
      simp only [ab,A,Matrix.of_apply,he,not_true_eq_false,false_and,ite_false]
      apply sum_eq_zero
      intro z _
      by_cases e : z.val.2 = y.val.2 <;> simp [h,e]
    obtain ⟨p,hp,ep⟩ := uniquePoint _ _ x.property.2.1 y.property.2.1 h
    let a : F := ⟨(p,y.val.2),hp.1,y.property.2.1,hp.2.2⟩
    have e1 : x.val.1 ≤ y.val.2 ↔ x.val.1 = p :=
      ⟨fun e => ep _ ⟨x.property.1,x.property.2.2,e⟩,fun e => e.le.trans hp.2.2⟩
    have e2 : y.val.1 ≤ x.val.2 ↔ y.val.1 = p :=
      ⟨fun e => ep _ ⟨y.property.1,e,y.property.2.2⟩,fun e => e.le.trans hp.2.1⟩
    rw [sum_eq_single a]
    · rw [ab]
      simp only [e1,e2]
      simp [a,A,h,hp.2.1,ne_comm];split_ifs <;> tauto
    · intro z _ hz
      rw [ab]
      by_cases he : z.val.2 = y.val.2
      · have hn : ¬z.val.1 ≤ x.val.2 := fun e =>
          hz (Subtype.ext (Prod.ext (ep _ ⟨z.property.1,e,z.property.2.2.trans he.le⟩) he))
        simp [hn]
      · simp [A,he]
    · simp
  have bab (x y : F) : (B*A*B) x y =
      if ¬ x.val.1 ≤ y.val.2 ∧ ¬ y.val.1 ≤ x.val.2 then 1 else 0 := by
    rw [Matrix.mul_apply]
    by_cases h : x.val.1 = y.val.1
    · have he := h.le.trans y.property.2.2
      simp only [ba,B,Matrix.of_apply,he,not_true_eq_false,false_and,ite_false]
      apply sum_eq_zero
      intro z _
      by_cases e : z.val.1 = y.val.1 <;> simp [h,e]
    obtain ⟨p,hp,ep⟩ := uniquePlane _ _ x.property.1 y.property.1 h
    let a : F := ⟨(y.val.1,p),y.property.1,hp.1,hp.2.2⟩
    have e1 : x.val.1 ≤ y.val.2 ↔ y.val.2 = p :=
      ⟨fun e => ep _ ⟨y.property.2.1,e,y.property.2.2⟩,fun e => hp.2.1.trans e.ge⟩
    have e2 : y.val.1 ≤ x.val.2 ↔ x.val.2 = p :=
      ⟨fun e => ep _ ⟨x.property.2.1,x.property.2.2,e⟩,fun e => hp.2.2.trans e.ge⟩
    rw [sum_eq_single a]
    · rw [ba]
      simp only [e1,e2]
      simp [a,B,h,hp.2.1,ne_comm];split_ifs <;> tauto
    · intro z _ hz
      rw [ba]
      by_cases he : z.val.1 = y.val.1
      · have hn : ¬x.val.1 ≤ z.val.2 := fun e =>
          hz (Subtype.ext (Prod.ext he (ep _ ⟨z.property.2.1,e,he.ge.trans z.property.2.2⟩)))
        simp [hn]
      · simp [B,he]
    · simp
  obtain ⟨qa,ra⟩ := clique (fun x : F => x.val.2) A q (by
    intro x
    rw [countA x.val.2 x.property.2.1,Nat.card_eq_fintype_card]
    simp [q]) (by
      intro x y
      by_cases h : x=y
      · subst y; simp [A]
      have hn : x.val.1 = y.val.1 → x.val.2 ≠ y.val.2 := fun e g => h (Subtype.ext (Prod.ext e g))
      simp [Matrix.one_apply,h,A];split_ifs <;> tauto)
  obtain ⟨qb,rb⟩ := clique (fun x : F => x.val.1) B q (by
    intro x
    rw [countB x.val.1 x.property.1,Nat.card_eq_fintype_card]
    simp [q]) (by
      intro x y
      by_cases h : x=y
      · subst y; simp [B]
      have hn : x.val.1 = y.val.1 → x.val.2 ≠ y.val.2 := fun e g => h (Subtype.ext (Prod.ext e g))
      simp [Matrix.one_apply,h,B];split_ifs <;> tauto)
  refine ⟨qa,qb,Matrix.ext (fun x y => (aba x y).trans (bab x y).symm),aba,?_⟩
  let l := Projectivization.mk k (1 : V) one_ne_zero
  have hb := countB l.submodule l.finrank_submodule
  obtain ⟨⟨x,_⟩⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card {x : F // x.val.1 = l.submodule} by rw [hb];omega)).1
  have hq : q ≠ 0 := by simp [q]
  rw [Fintype.linearIndependent_iff]
  intro f he
  have hh (y : F) := congrArg (fun M : Matrix F F ℤ => M x y) he
  simp only [Fin.sum_univ_succ,Finset.sum_empty,Fintype.sum_empty,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.zero_apply,Matrix.one_apply,Matrix.cons_val_zero,Matrix.cons_val_succ] at hh
  have f0 : f 0 = 0 := by
    have h := hh x
    rw [ab,ba,aba] at h
    simpa [A,B,x.property.2.2] using h
  have f1 : f 1 = 0 := by
    obtain ⟨y,_,hn⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ y,A x y) ≠ 0 by rw [ra];exact hq)
    simp [A] at hn
    have h := hh y
    rw [ab,ba,aba] at h
    have ht := x.property.2.2.trans hn.1.le
    simpa [A,B,f0,hn.1,hn.2,ht,y.property.2.2] using h
  have f2 : f 2 = 0 := by
    obtain ⟨y,_,hn⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ y,B x y) ≠ 0 by rw [rb];exact hq)
    simp [B] at hn
    have h := hh y
    rw [ab,ba,aba] at h
    have ht := hn.1.le.trans y.property.2.2
    simpa [A,B,f0,hn.1,hn.2,ht,y.property.2.2] using h
  have f3 : f 3 = 0 := by
    obtain ⟨y,_,hn⟩ := exists_ne_zero_of_sum_ne_zero
      (show (∑ y,(A*B) x y) ≠ 0 by rw [rowTimes ra rb];exact mul_ne_zero hq hq)
    rw [ab] at hn
    simp at hn
    have n : ¬ x.val.1 ≤ y.val.2 := fun a => hn.2.2
      ((uniquePlane _ _ x.property.1 y.property.1 hn.2.1).unique
        ⟨x.property.2.1,x.property.2.2,hn.1⟩ ⟨y.property.2.1,a,y.property.2.2⟩)
    have h := hh y
    rw [ab,ba,aba] at h
    simpa [A,B,f0,hn.1,hn.2.1,hn.2.2,n] using h
  have f4 : f 4 = 0 := by
    obtain ⟨y,_,hn⟩ := exists_ne_zero_of_sum_ne_zero
      (show (∑ y,(B*A) x y) ≠ 0 by rw [rowTimes rb ra];exact mul_ne_zero hq hq)
    rw [ba] at hn
    simp at hn
    have n : ¬ y.val.1 ≤ x.val.2 := fun a => hn.2.2
      ((uniquePlane _ _ x.property.1 y.property.1 hn.2.1).unique
        ⟨x.property.2.1,x.property.2.2,a⟩ ⟨y.property.2.1,hn.1,y.property.2.2⟩)
    have h := hh y
    rw [ab,ba,aba] at h
    simpa [A,B,f0,hn.1,hn.2.1,hn.2.2,n] using h
  have f5 : f 5 = 0 := by
    obtain ⟨y,_,hn⟩ := exists_ne_zero_of_sum_ne_zero
      (show (∑ y,(A*B*A) x y) ≠ 0 by rw [rowTimes (rowTimes ra rb) ra];exact mul_ne_zero (mul_ne_zero hq hq) hq)
    have h := hh y
    change f 0 * _ + (f 1 * _ + (f 2 * _ + (f 3 * _ + (f 4 * _ + (f 5 * _ + _))))) = 0 at h
    simp [f0,f1,f2,f3,f4] at h
    exact h.resolve_right hn
  intro i
  fin_cases i
  · exact f0
  · exact f1
  · exact f2
  · exact f3
  · exact f4
  · exact f5
