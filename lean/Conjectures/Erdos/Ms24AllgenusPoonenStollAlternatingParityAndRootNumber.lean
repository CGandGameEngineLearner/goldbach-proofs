import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.GaussSum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Ring

namespace E8
open Finset AddSubgroup
noncomputable section
variable {A : Type} [AddCommGroup A] {n : ℕ} (β : A →+ A →+ ZMod n)
    (alt : ∀ u, β u u = 0) (nd : ∀ u, (∀ v, β u v = 0) → u = 0)

include alt in
lemma skew (x y : A) : β x y = -β y x := by
  have w := alt (x+y)
  rw [map_add β,AddMonoidHom.add_apply,map_add,map_add,alt,alt,zero_add,add_zero] at w
  exact eq_neg_of_add_eq_zero_left w

include alt nd in
lemma generators [Fintype A] [NeZero n] [Nontrivial A] :
    ∃ x y : A, β x y ≠ 0 ∧
      (β x).range = zmultiples (β x y) ∧ (β y).range = zmultiples (β y x) ∧
      (β x).range = (β y).range := by
  classical
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun x => Nat.card (β x).range) univ_nonempty
  obtain ⟨b,eb⟩ := ((β x).range.isAddCyclic_iff_exists_zmultiples_eq).mp inferInstance
  have hb : b ∈ (β x).range := eb ▸ mem_zmultiples b
  obtain ⟨y,rfl⟩ := AddMonoidHom.mem_range.mp hb
  have ey : zmultiples (β y x) = (β x).range := by
    rw [skew β alt y x,zmultiples_neg,eb]
  have le : (β x).range ≤ (β y).range := by
    rw [← ey]
    exact zmultiples_le_of_mem (AddMonoidHom.mem_range.mpr ⟨x,rfl⟩)
  have hxy := AddSubgroup.eq_of_le_of_card_ge le (hx y (mem_univ _))
  refine ⟨x,y,?_,eb.symm,hxy.symm.trans ey.symm,hxy⟩
  intro h
  obtain ⟨z,hz⟩ := exists_ne (0 : A)
  apply hz
  apply nd
  intro t
  have e : (⊥ : AddSubgroup (ZMod n)) = (β z).range := by
    apply AddSubgroup.eq_of_le_of_card_ge bot_le
    have l := hx z (mem_univ _)
    have zero : zmultiples (0 : ZMod n) = ⊥ := by
      ext a; simp [mem_zmultiples_iff, eq_comm]
    rw [← eb,h,zero] at l
    exact l
  have r : β z t ∈ (β z).range := AddMonoidHom.mem_range.mpr ⟨t,rfl⟩
  rwa [← e,mem_bot] at r

include alt nd in
lemma sectionOf (x y : A) (C : AddSubgroup (ZMod n))
    (hx : (β x).range = zmultiples (β x y)) (hy : (β y).range = C)
    (hg : C = zmultiples (β y x)) :
    ∃ f : C →+ A, ∀ u : C, β y (f u) = u.val ∧ f u ∈ zmultiples x := by
  classical
  let g : zmultiples x →+ C :=
    { toFun := fun t => ⟨β y t, by rw [← hy];exact AddMonoidHom.mem_range.mpr ⟨_,rfl⟩⟩
      map_zero' := Subtype.ext (map_zero (β y))
      map_add' := fun t v => Subtype.ext (map_add (β y) t.val v.val) }
  have inj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro t e
    have h : β t.val y = 0 := by
      rw [skew β alt]
      have q : β y t.val = 0 := congrArg Subtype.val e
      rw [q,neg_zero]
    apply Subtype.ext
    apply nd
    intro a
    have ht := t.property
    obtain ⟨k,hk⟩ := mem_zmultiples_iff.mp ht
    have hm : β x a ∈ (β x).range := AddMonoidHom.mem_range.mpr ⟨a,rfl⟩
    rw [hx] at hm
    obtain ⟨m,em⟩ := mem_zmultiples_iff.mp hm
    rw [← hk,map_zsmul,AddMonoidHom.zsmul_apply] at h ⊢
    rw [← em,smul_comm,h,smul_zero]
  have surj : Function.Surjective g := by
    intro u
    have hu : u.val ∈ zmultiples (β y x) := hg.le u.property
    obtain ⟨k,hk⟩ := mem_zmultiples_iff.mp hu
    refine ⟨⟨k • x,mem_zmultiples_iff.mpr ⟨k,rfl⟩⟩,Subtype.ext ?_⟩
    change β y (k • x) = u.val
    rw [map_zsmul,hk]
  let e : zmultiples x ≃+ C := AddEquiv.ofBijective g ⟨inj,surj⟩
  exact ⟨(zmultiples x).subtype.comp e.symm.toAddMonoidHom,
    fun u => ⟨congrArg Subtype.val (e.apply_symm_apply u),(e.symm u).property⟩⟩
end
end E8

namespace E8
open AddSubgroup
noncomputable section

lemma orthSplit {A : Type} [AddCommGroup A] {n : ℕ} (β : A →+ A →+ ZMod n)
    (alt : ∀ u, β u u = 0) (nd : ∀ u, (∀ v, β u v = 0) → u = 0)
    [Fintype A] [NeZero n] [Nontrivial A] :
    ∃ (C : AddSubgroup (ZMod n)) (H : AddSubgroup A) (f : C × H →+ A),
      Nat.card H < Nat.card A ∧ Nonempty (A ≃+ (C × C) × H) ∧ Function.Injective f ∧
      (∀ v w : C × H, β (f v) (f w) = β v.2.val w.2.val) ∧
      (∀ u : H, (∀ v : H, β u.val v.val = 0) → u = 0) := by
  classical
  obtain ⟨x,y,hxy,hx,hy,e⟩ := generators β alt nd
  let C := (β x).range
  let H := (β x).ker ⊓ (β y).ker
  obtain ⟨u,hu⟩ := sectionOf β alt nd x y C hx e.symm (e.trans hy)
  obtain ⟨v,hv⟩ := sectionOf β alt nd y x C hy rfl hx
  have xb (t : H) : β x t.val = 0 := t.property.1
  have yb (t : H) : β y t.val = 0 := t.property.2
  have us (a : C) (z : A) (h : β x z = 0) : β (u a) z = 0 := by
    obtain ⟨m,hm⟩ := mem_zmultiples_iff.mp (hu a).2
    rw [← hm, map_zsmul β, AddMonoidHom.zsmul_apply, h, smul_zero]
  have vs (a : C) (z : A) (h : β y z = 0) : β (v a) z = 0 := by
    obtain ⟨m,hm⟩ := mem_zmultiples_iff.mp (hv a).2
    rw [← hm, map_zsmul β, AddMonoidHom.zsmul_apply, h, smul_zero]
  have xu (a : C) : β x (u a) = 0 := by rw [skew β alt,us _ _ (alt x),neg_zero]
  have yv (a : C) : β y (v a) = 0 := by rw [skew β alt,vs _ _ (alt y),neg_zero]
  let g : (C × C) × H →+ A :=
    { toFun := fun w => u w.1.1 + v w.1.2 + w.2.val
      map_zero' := by simp
      map_add' := by intro a b; simp; abel }
  have gi : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨a,b⟩,t⟩ eq
    change u a + v b + t.val = 0 at eq
    have ea := congrArg (β y) eq
    have eb := congrArg (β x) eq
    simp only [map_add,map_zero,(hu a).1,yv,yb,add_zero] at ea
    simp only [map_add,map_zero,(hv b).1,xu,xb,zero_add,add_zero] at eb
    have h1 : a = 0 := Subtype.ext ea
    have h2 : b = 0 := Subtype.ext eb
    subst a b
    simp only [map_zero,zero_add] at eq
    have h3 : t = 0 := Subtype.ext eq
    subst t
    rfl
  have gs : Function.Surjective g := by
    intro t
    let a : C := ⟨β y t,e.ge (AddMonoidHom.mem_range.mpr ⟨t,rfl⟩)⟩
    let b : C := ⟨β x t,AddMonoidHom.mem_range.mpr ⟨t,rfl⟩⟩
    have w : t - (u a + v b) ∈ H := by
      constructor
      · change β x (t - (u a + v b)) = 0
        rw [map_sub,map_add,xu,zero_add,(hv b).1]
        exact sub_self _
      · change β y (t - (u a + v b)) = 0
        rw [map_sub,map_add,yv,add_zero,(hu a).1]
        exact sub_self _
    exact ⟨((a,b),⟨_,w⟩),add_sub_cancel _ _⟩
  let f : C × H →+ A :=
    { toFun := fun w => u w.1 + w.2.val
      map_zero' := by simp
      map_add' := by intro a b; simp; abel }
  refine ⟨C,H,f,?_,⟨(AddEquiv.ofBijective g ⟨gi,gs⟩).symm⟩,?_,?_,?_⟩
  · have ne : H ≠ ⊤ := by
      intro hh
      have h : y ∈ H := hh.symm ▸ mem_top _
      exact hxy h.1
    have lt : Nat.card H < Nat.card (⊤ : AddSubgroup A) :=
      lt_of_not_ge (fun ha => ne (eq_of_le_of_card_ge le_top ha))
    simpa using lt
  · intro a b h
    have e' : g ((a.1,0),a.2) = g ((b.1,0),b.2) := by simpa [g,f] using h
    have k := gi e'
    exact Prod.ext (congrArg (fun t => t.1.1) k) (congrArg (fun t : (C × C) × H => t.2) k)
  · rintro ⟨a,b⟩ ⟨c,d⟩
    change β (u a + b.val) (u c + d.val) = _
    rw [map_add β,AddMonoidHom.add_apply,map_add,map_add,us _ _ (xu _),us _ _ (xb _),
      skew β alt b.val (u c),us _ _ (xb _),neg_zero,zero_add,zero_add,zero_add]
  · intro w hw
    apply Subtype.ext
    apply nd
    intro a
    obtain ⟨⟨⟨b,c⟩,t⟩,rfl⟩ := gs a
    change β w.val (u b + v c + t.val) = 0
    rw [map_add,map_add,hw,skew β alt w.val (u b),skew β alt w.val (v c),
      us _ _ (xb _),vs _ _ (yb _),neg_zero,zero_add,zero_add]
end
end E8

open scoped Classical
namespace E8
theorem cardinal {A : Type} [AddCommGroup A] [Fintype A] (L : AddSubgroup A) (e : A ≃+ L × L) :
    (∃ k : ℕ, Fintype.card A = k ^ 2) ∧ (∃ d : ℕ, Fintype.card {x : A // 2 • x = 0} = 4 ^ d) := by
  constructor
  · exact ⟨Fintype.card L, by rw [Fintype.card_congr e.toEquiv,Fintype.card_prod,pow_two]⟩
  let K : AddSubgroup L :=
    { carrier := {x | 2 • x = 0}
      zero_mem' := nsmul_zero _, add_mem' := fun {x y} hx hy => by
        change 2 • (x+y) = 0
        rw [nsmul_add,show 2 • x = 0 from hx,show 2 • y = 0 from hy,zero_add]
      neg_mem' := fun {x} hx => by
        change 2 • (-x) = 0
        rw [smul_neg,show 2 • x = 0 from hx,neg_zero] }
  let _ : Module (ZMod 2) K := AddCommGroup.zmodModule (fun x => Subtype.ext x.property)
  let f : {x : A // 2 • x = 0} ≃ K × K :=
    { toFun := fun x =>
        have h : 2 • e x.val = 0 := by rw [← map_nsmul,x.property,map_zero]
        (⟨(e x.val).1,congrArg Prod.fst h⟩,⟨(e x.val).2,congrArg Prod.snd h⟩)
      invFun := fun y => ⟨e.symm (y.1.val,y.2.val), by
        rw [← map_nsmul, show 2 • (y.1.val,y.2.val) = (0 : L × L) from
          Prod.ext y.1.property y.2.property,map_zero]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Prod.ext
        (Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (y.1.val,y.2.val))))
        (Subtype.ext (congrArg Prod.snd (e.apply_symm_apply (y.1.val,y.2.val)))) }
  refine ⟨Module.finrank (ZMod 2) K, ?_⟩
  rw [Fintype.card_congr f,Fintype.card_prod,Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card,← mul_pow, show (2:ℕ)*2=4 by rfl]
end E8

namespace E8
open scoped Classical
private theorem recurseCore
    {n : ℕ} [NeZero n] (k : ℕ) :
    ∀ (A : Type) [AddCommGroup A] [Fintype A], Nat.card A = k →
      ∀ (β : A →+ A →+ ZMod n), (∀ u, β u u = 0) →
      (∀ u, (∀ v, β u v = 0) → u = 0) →
      ∃ L : AddSubgroup A, (∀ x ∈ L, ∀ y ∈ L, β x y = 0) ∧ Nonempty (A ≃+ L × L) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro A _ _ h β alt nd
    rcases subsingleton_or_nontrivial A with ha|ha
    · let f : A →+ (⊥ : AddSubgroup A) × (⊥ : AddSubgroup A) := 0
      refine ⟨⊥,fun x _ y _ => ?_,⟨AddEquiv.ofBijective f ⟨fun _ _ _ => Subsingleton.elim _ _,
        fun z => ⟨0,Subsingleton.elim _ _⟩⟩⟩⟩
      rw [Subsingleton.elim y x,alt]
    obtain ⟨C,H,f,lt,⟨e⟩,inj,form,nondeg⟩ := orthSplit β alt nd
    let b : H →+ H →+ ZMod n :=
      { toFun := fun x => (β x.val).comp H.subtype
        map_zero' := by ext; simp
        map_add' := by intros;ext;simp }
    obtain ⟨L,iso,⟨u⟩⟩ := ih (Nat.card H) (lt.trans_eq h) H rfl b (fun x => alt x.val) nondeg
    let j : C × L →+ A := f.comp ((AddMonoidHom.id C).prodMap L.subtype)
    have ji : Function.Injective j := by
      intro x y eq
      have w : (x.1,x.2.val) = (y.1,y.2.val) := inj eq
      exact Prod.ext (congrArg (@Prod.fst C H) w) (Subtype.ext (congrArg (@Prod.snd C H) w))
    let a : C × L ≃+ j.range := AddEquiv.ofBijective j.rangeRestrict
      ⟨fun _ _ h => ji (congrArg Subtype.val h),j.rangeRestrict_surjective⟩
    refine ⟨j.range,?_,⟨e.trans (((AddEquiv.refl _).prodCongr u).trans
      ((AddEquiv.prodProdProdComm C C L L).trans (a.prodCongr a)))⟩⟩
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact (form (x.1,x.2.val) (y.1,y.2.val)).trans (iso _ x.2.property _ y.2.property)
theorem alternating : (∀ (A : Type) [AddCommGroup A] [Fintype A] (n : ℕ), 1 ≤ n →
  (∀ x : A, n • x = 0) →
  ∀ (β : A →+ A →+ ZMod n),
    (∀ x : A, β x x = 0) →
    (∀ x : A, (∀ y : A, β x y = 0) → x = 0) →
    (∃ L : AddSubgroup A, (∀ x ∈ L, ∀ y ∈ L, β x y = 0) ∧ Nonempty (A ≃+ L × L)) ∧
    (∃ k : ℕ, Fintype.card A = k ^ 2) ∧
    (∃ d : ℕ, Fintype.card {x : A // 2 • x = 0} = 4 ^ d)) := by
  intro A _ _ n hn _ β alt nd
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨L,iso,⟨e⟩⟩ := recurseCore (Nat.card A) A rfl β alt nd
  exact ⟨⟨L,iso,⟨e⟩⟩,cardinal L e⟩
end E8

open scoped Classical
namespace E8
theorem gauss : (∀ (q : ℕ) [Fact (Nat.Prime q)], q ≠ 2 →
  let δ : ℤ := (-1 : ℤ) ^ ((q - 1) / 2)
  let G : ℂ := Finset.univ.sum (fun a : ZMod q =>
    ((@legendreSym q _ (a.val : ℤ) : ℤ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (q : ℂ)))
  G ^ 2 = ((δ * (q : ℤ) : ℤ) : ℂ) ∧
  ∀ g : ℕ, (G / (Real.sqrt (q : ℝ) : ℂ)) ^ (2 * g) = (δ : ℂ) ^ g) := by
  intro q hq h2 δ G
  have co : ringChar (ZMod q) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have ho : q % 2 = 1 := Nat.odd_iff.mp (hq.out.odd_of_ne_two h2)
  let χ := (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)
  have hn : χ ≠ 1 := (MulChar.ringHomComp_ne_one_iff
    (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)).mpr (quadraticChar_ne_one co)
  have he : G = gaussSum χ ZMod.stdAddChar := by
    unfold G gaussSum
    apply Finset.sum_congr rfl
    intro a _
    have e := ZMod.stdAddChar_coe (N := q) (a.val : ℤ)
    rw [Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_natCast] at e
    simp only [χ,MulChar.ringHomComp_apply,Int.coe_castRingHom,legendreSym,
      Int.cast_natCast,ZMod.natCast_zmod_val,e]
  have hs : G^2 = ((δ * (q : ℤ) : ℤ) : ℂ) := by
    rw [he,gaussSum_sq hn ((quadraticChar_isQuadratic _).comp _) (ZMod.isPrimitive_stdAddChar q)]
    unfold χ δ
    rw [MulChar.ringHomComp_apply, quadraticChar_neg_one co,ZMod.card,
      ZMod.χ₄_eq_neg_one_pow ho,show q / 2 = (q-1)/2 by omega]
    simp
  refine ⟨hs,fun g => ?_⟩
  have hnq : (q:ℂ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
  have hr : (Real.sqrt (q:ℝ):ℂ)^2 = (q:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  rw [pow_mul,div_pow,hs,hr,Int.cast_mul,Int.cast_natCast,mul_div_cancel_right₀ _ hnq]
end E8

open scoped Classical
namespace E8
open Finset

private def sg (v : Bool) : ℤ := if v then -1 else 1
private def fl (v : Bool) (q : ℕ) := xor v (q % 4 = 3)
private def delta (q : ℕ) : ℤ := (-1)^((q-1)/2)
private def two (q : ℕ) : ℤ := if q % 8 = 3 ∨ q % 8 = 5 then -1 else 1

private lemma delta_eval {q : ℕ} (h : q % 2 = 1) :
    delta q = if q % 4 = 3 then -1 else 1 := by
  unfold delta
  rw [show (q-1)/2 = q/2 by omega]
  split
  · exact ZMod.neg_one_pow_div_two_of_three_mod_four (by assumption)
  · exact ZMod.neg_one_pow_div_two_of_one_mod_four (by omega)

private lemma star {p q : ℕ} [Fact p.Prime] (v : Bool) (hq : q % 2=1) :
    legendreSym p (delta q * q) =
    legendreSym p (sg (fl v q)) * legendreSym p (sg v * q) := by
  rw [← legendreSym.mul,delta_eval hq]
  congr 1
  cases v <;> by_cases h : q % 4=3 <;> simp [sg,fl,h]

private lemma reciprocity {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) :
    legendreSym p (delta q * q) = legendreSym q p := by
  have q1 := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : q.Prime)).mpr hq
  have p1 := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : p.Prime)).mpr hp
  have pw (k : ℕ) : legendreSym p ((-1)^k) = (legendreSym p (-1))^k := by
    induction k with
    | zero => simp [legendreSym.at_one]
    | succ k ih => rw [pow_succ,legendreSym.mul,ih,pow_succ]
  unfold delta
  rw [legendreSym.mul,pw,legendreSym.at_neg_one hp,ZMod.χ₄_eq_neg_one_pow p1,
      show (q-1)/2=q/2 by omega, ← pow_mul,legendreSym.quadratic_reciprocity' hp hq]

private lemma flip_data {q r : ℕ} (v : Bool) (hq : q % 2=1) (hr : r % 2=1)
    (he : ((sg v * q : ℤ) : ZMod 8) = ((sg (!v) * r : ℤ) : ZMod 8)) :
    fl (!v) r = fl v q ∧ two r = two q ∧ delta r = -delta q := by
  rw [ZMod.intCast_eq_intCast_iff'] at he
  have pairs : (q % 4=3 ∧ r % 4=1 ∨ q % 4=1 ∧ r % 4=3) ∧
      ((q % 8=3 ∨ q % 8=5) ↔ (r % 8=3 ∨ r % 8=5)) := by
    cases v <;> norm_num [sg] at he <;> omega
  obtain ⟨ep,eight⟩ := pairs
  unfold two fl
  simp only [eight,delta_eval hq,delta_eval hr]
  rcases ep with ⟨l,k⟩|⟨l,k⟩ <;> cases v <;> simp [l,k]

private lemma same_data {q r : ℕ} (v : Bool) (hq : q % 2=1) (hr : r % 2=1)
    (he : ((sg v * q : ℤ) : ZMod 8) = ((sg v * r : ℤ) : ZMod 8)) :
    fl v r = fl v q ∧ two r = two q ∧ delta r = delta q := by
  rw [ZMod.intCast_eq_intCast_iff'] at he
  have e : r % 4=q % 4 ∧ r % 8=q % 8 := by
    cases v <;> norm_num [sg] at he <;> omega
  unfold two fl
  rw [delta_eval hq,delta_eval hr,e.1,e.2]
  exact ⟨rfl,rfl,rfl⟩

theorem twist : (∀ (g m : ℕ) (p : Fin m → ℕ) (hp : ∀ i : Fin m, Nat.Prime (p i)),
  (∀ i : Fin m, p i ≠ 2) →
  Function.Injective p →
  ∀ (wPos wNeg : ℤ), (wPos = 1 ∨ wPos = -1) → (wNeg = 1 ∨ wNeg = -1) →
    ∀ (a2Pos a2Neg : ℕ) (a : Fin m → ℕ),
      let wTwist : Bool → ℕ → ℤ := fun σ q =>
        let flipF : Bool := xor σ (q % 4 = 3)
        let wF : ℤ := if flipF then wNeg else wPos
        let a2F : ℕ := if flipF then a2Neg else a2Pos
        let δ : ℤ := (-1 : ℤ) ^ ((q - 1) / 2)
        let qstar : ℤ := δ * (q : ℤ)
        let chi2 : ℤ := if q % 8 = 3 ∨ q % 8 = 5 then -1 else 1
        wF * chi2 ^ a2F *
          Finset.univ.prod (fun i : Fin m => (@legendreSym (p i) ⟨hp i⟩ qstar) ^ (a i)) *
          δ ^ g
      (∀ (q : ℕ) [Fact (Nat.Prime q)], q ≠ 2 → (∀ i : Fin m, q ≠ p i) →
        let qstar : ℤ := (-1 : ℤ) ^ ((q - 1) / 2) * (q : ℤ)
        ∀ i : Fin m, @legendreSym (p i) ⟨hp i⟩ qstar = @legendreSym q _ (p i : ℤ)) ∧
      (∀ (σ₁ σ₂ : Bool) (q₁ q₂ : ℕ),
        Nat.Prime q₁ → q₁ ≠ 2 → (∀ i : Fin m, q₁ ≠ p i) →
        Nat.Prime q₂ → q₂ ≠ 2 → (∀ i : Fin m, q₂ ≠ p i) →
        σ₂ = !σ₁ →
        let d₁ : ℤ := (if σ₁ then -1 else 1) * (q₁ : ℤ)
        let d₂ : ℤ := (if σ₂ then -1 else 1) * (q₂ : ℤ)
        (d₁ : ZMod 8) = (d₂ : ZMod 8) →
        (∀ i : Fin m, @legendreSym (p i) ⟨hp i⟩ d₁ = @legendreSym (p i) ⟨hp i⟩ d₂) →
        wTwist σ₂ q₂ = (-1 : ℤ) ^ g * wTwist σ₁ q₁) ∧
      (∀ (σ : Bool) (q₁ q₂ : ℕ) (i₀ : Fin m),
        Nat.Prime q₁ → q₁ ≠ 2 → (∀ i : Fin m, q₁ ≠ p i) →
        Nat.Prime q₂ → q₂ ≠ 2 → (∀ i : Fin m, q₂ ≠ p i) →
        let d₁ : ℤ := (if σ then -1 else 1) * (q₁ : ℤ)
        let d₂ : ℤ := (if σ then -1 else 1) * (q₂ : ℤ)
        (d₁ : ZMod 8) = (d₂ : ZMod 8) →
        (∀ i : Fin m, i ≠ i₀ → @legendreSym (p i) ⟨hp i⟩ d₁ = @legendreSym (p i) ⟨hp i⟩ d₂) →
        @legendreSym (p i₀) ⟨hp i₀⟩ d₂ = -@legendreSym (p i₀) ⟨hp i₀⟩ d₁ →
        wTwist σ q₂ = (-1 : ℤ) ^ (a i₀) * wTwist σ q₁)) := by
  intro g m p hp oddp _ wp wn _ _ ap an a twist
  let term (i : Fin m) (q : ℕ) : ℤ := @legendreSym (p i) ⟨hp i⟩ (delta q * q) ^ a i
  let vals (b : Bool) (q : ℕ) :=
    (if b then wn else wp) * two q ^ (if b then an else ap)
  constructor
  · intro q qp hq _ qs i
    let _ : Fact (p i).Prime := ⟨hp i⟩
    exact reciprocity (oddp i) hq
  constructor
  · intro v v' q r qp eq _ rp er _ vv d1 d2 he same
    subst v'
    have hq := qp.mod_two_eq_one_iff_ne_two.mpr eq
    have hr := rp.mod_two_eq_one_iff_ne_two.mpr er
    obtain ⟨hf,ht,hd⟩ := flip_data (q:=q) (r:=r) v hq hr he
    have pe : (∏ i, term i r) = ∏ i, term i q := by
      refine prod_congr rfl ?_
      intro i _
      let _ : Fact (p i).Prime := ⟨hp i⟩
      have hh : legendreSym (p i) (sg v * q) = legendreSym (p i) (sg (!v) * r) := same i
      unfold term
      rw [star (!v) hr,star v hq,hh,hf]
    change vals (fl (!v) r) r * (∏ i, term i r) * delta r ^ g =
      (-1:ℤ)^g * (vals (fl v q) q * (∏ i, term i q) * delta q ^ g)
    unfold vals
    rw [hf,ht,pe,hd,neg_pow]
    ring
  · intro v q r j qp eq _ rp er _ d1 d2 he same flip
    have hq := qp.mod_two_eq_one_iff_ne_two.mpr eq
    have hr := rp.mod_two_eq_one_iff_ne_two.mpr er
    obtain ⟨hf,ht,hd⟩ := same_data (q:=q) (r:=r) v hq hr he
    have pe : (∏ i, term i r) = (-1:ℤ)^(a j) * ∏ i, term i q := by
      have aux : (∏ i ∈ univ.erase j, term i r) = ∏ i ∈ univ.erase j, term i q := by
        refine prod_congr rfl ?_
        intro i hi
        let _ : Fact (p i).Prime := ⟨hp i⟩
        have hh : legendreSym (p i) (sg v * q) = legendreSym (p i) (sg v * r) :=
          same i (mem_erase.mp hi).1
        unfold term
        rw [star v hr,star v hq,hh,hf]
      have main : term j r = (-1:ℤ)^(a j) * term j q := by
        let _ : Fact (p j).Prime := ⟨hp j⟩
        have hh : legendreSym (p j) (sg v * r) = -legendreSym (p j) (sg v * q) := flip
        unfold term
        rw [star v hr,star v hq,hf,hh,mul_neg,neg_pow]
      rw [← mul_prod_erase _ (fun i => term i r) (mem_univ j),
        ← mul_prod_erase _ (fun i => term i q) (mem_univ j),aux,main,mul_assoc]
    change vals (fl v r) r * (∏ i, term i r) * delta r ^ g =
      (-1:ℤ)^(a j) * (vals (fl v q) q * (∏ i, term i q) * delta q ^ g)
    unfold vals
    rw [hf,ht,pe,hd]
    ring
end E8

open scoped Classical
theorem E8.finish (H : (∀ (A : Type) [AddCommGroup A] [Fintype A] (n : ℕ), 1 ≤ n →
  (∀ x : A, n • x = 0) →
  ∀ (β : A →+ A →+ ZMod n),
    (∀ x : A, β x x = 0) →
    (∀ x : A, (∀ y : A, β x y = 0) → x = 0) →
    (∃ L : AddSubgroup A, (∀ x ∈ L, ∀ y ∈ L, β x y = 0) ∧ Nonempty (A ≃+ L × L)) ∧
    (∃ k : ℕ, Fintype.card A = k ^ 2) ∧
    (∃ d : ℕ, Fintype.card {x : A // 2 • x = 0} = 4 ^ d))) : (letI := Classical.propDecidable;
(∀ (A : Type) [AddCommGroup A] [Fintype A] (n : ℕ), 1 ≤ n →
  (∀ x : A, n • x = 0) →
  ∀ (β : A →+ A →+ ZMod n),
    (∀ x : A, β x x = 0) →
    (∀ x : A, (∀ y : A, β x y = 0) → x = 0) →
    (∃ L : AddSubgroup A, (∀ x ∈ L, ∀ y ∈ L, β x y = 0) ∧ Nonempty (A ≃+ L × L)) ∧
    (∃ k : ℕ, Fintype.card A = k ^ 2) ∧
    (∃ d : ℕ, Fintype.card {x : A // 2 • x = 0} = 4 ^ d)) ∧
(∀ (q : ℕ) [Fact (Nat.Prime q)], q ≠ 2 →
  let δ : ℤ := (-1 : ℤ) ^ ((q - 1) / 2)
  let G : ℂ := Finset.univ.sum (fun a : ZMod q =>
    ((@legendreSym q _ (a.val : ℤ) : ℤ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (q : ℂ)))
  G ^ 2 = ((δ * (q : ℤ) : ℤ) : ℂ) ∧
  ∀ g : ℕ, (G / (Real.sqrt (q : ℝ) : ℂ)) ^ (2 * g) = (δ : ℂ) ^ g) ∧
(∀ (g m : ℕ) (p : Fin m → ℕ) (hp : ∀ i : Fin m, Nat.Prime (p i)),
  (∀ i : Fin m, p i ≠ 2) →
  Function.Injective p →
  ∀ (wPos wNeg : ℤ), (wPos = 1 ∨ wPos = -1) → (wNeg = 1 ∨ wNeg = -1) →
    ∀ (a2Pos a2Neg : ℕ) (a : Fin m → ℕ),
      let wTwist : Bool → ℕ → ℤ := fun σ q =>
        let flipF : Bool := xor σ (q % 4 = 3)
        let wF : ℤ := if flipF then wNeg else wPos
        let a2F : ℕ := if flipF then a2Neg else a2Pos
        let δ : ℤ := (-1 : ℤ) ^ ((q - 1) / 2)
        let qstar : ℤ := δ * (q : ℤ)
        let chi2 : ℤ := if q % 8 = 3 ∨ q % 8 = 5 then -1 else 1
        wF * chi2 ^ a2F *
          Finset.univ.prod (fun i : Fin m => (@legendreSym (p i) ⟨hp i⟩ qstar) ^ (a i)) *
          δ ^ g
      (∀ (q : ℕ) [Fact (Nat.Prime q)], q ≠ 2 → (∀ i : Fin m, q ≠ p i) →
        let qstar : ℤ := (-1 : ℤ) ^ ((q - 1) / 2) * (q : ℤ)
        ∀ i : Fin m, @legendreSym (p i) ⟨hp i⟩ qstar = @legendreSym q _ (p i : ℤ)) ∧
      (∀ (σ₁ σ₂ : Bool) (q₁ q₂ : ℕ),
        Nat.Prime q₁ → q₁ ≠ 2 → (∀ i : Fin m, q₁ ≠ p i) →
        Nat.Prime q₂ → q₂ ≠ 2 → (∀ i : Fin m, q₂ ≠ p i) →
        σ₂ = !σ₁ →
        let d₁ : ℤ := (if σ₁ then -1 else 1) * (q₁ : ℤ)
        let d₂ : ℤ := (if σ₂ then -1 else 1) * (q₂ : ℤ)
        (d₁ : ZMod 8) = (d₂ : ZMod 8) →
        (∀ i : Fin m, @legendreSym (p i) ⟨hp i⟩ d₁ = @legendreSym (p i) ⟨hp i⟩ d₂) →
        wTwist σ₂ q₂ = (-1 : ℤ) ^ g * wTwist σ₁ q₁) ∧
      (∀ (σ : Bool) (q₁ q₂ : ℕ) (i₀ : Fin m),
        Nat.Prime q₁ → q₁ ≠ 2 → (∀ i : Fin m, q₁ ≠ p i) →
        Nat.Prime q₂ → q₂ ≠ 2 → (∀ i : Fin m, q₂ ≠ p i) →
        let d₁ : ℤ := (if σ then -1 else 1) * (q₁ : ℤ)
        let d₂ : ℤ := (if σ then -1 else 1) * (q₂ : ℤ)
        (d₁ : ZMod 8) = (d₂ : ZMod 8) →
        (∀ i : Fin m, i ≠ i₀ → @legendreSym (p i) ⟨hp i⟩ d₁ = @legendreSym (p i) ⟨hp i⟩ d₂) →
        @legendreSym (p i₀) ⟨hp i₀⟩ d₂ = -@legendreSym (p i₀) ⟨hp i₀⟩ d₁ →
        wTwist σ q₂ = (-1 : ℤ) ^ (a i₀) * wTwist σ q₁))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · convert H using 1
    all_goals congr! 65
  · have G := E8.gauss
    dsimp only at G ⊢
    convert G using 1
    all_goals congr! 90
  · have T := E8.twist
    dsimp only at T ⊢
    convert T using 1
    all_goals congr! 105

theorem Conjectures.Erdos.Ms24AllgenusPoonenStollAlternatingParityAndRootNumber : (letI := Classical.propDecidable;
(∀ (A : Type) [AddCommGroup A] [Fintype A] (n : ℕ), 1 ≤ n →
  (∀ x : A, n • x = 0) →
  ∀ (β : A →+ A →+ ZMod n),
    (∀ x : A, β x x = 0) →
    (∀ x : A, (∀ y : A, β x y = 0) → x = 0) →
    (∃ L : AddSubgroup A, (∀ x ∈ L, ∀ y ∈ L, β x y = 0) ∧ Nonempty (A ≃+ L × L)) ∧
    (∃ k : ℕ, Fintype.card A = k ^ 2) ∧
    (∃ d : ℕ, Fintype.card {x : A // 2 • x = 0} = 4 ^ d)) ∧
(∀ (q : ℕ) [Fact (Nat.Prime q)], q ≠ 2 →
  let δ : ℤ := (-1 : ℤ) ^ ((q - 1) / 2)
  let G : ℂ := Finset.univ.sum (fun a : ZMod q =>
    ((@legendreSym q _ (a.val : ℤ) : ℤ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (q : ℂ)))
  G ^ 2 = ((δ * (q : ℤ) : ℤ) : ℂ) ∧
  ∀ g : ℕ, (G / (Real.sqrt (q : ℝ) : ℂ)) ^ (2 * g) = (δ : ℂ) ^ g) ∧
(∀ (g m : ℕ) (p : Fin m → ℕ) (hp : ∀ i : Fin m, Nat.Prime (p i)),
  (∀ i : Fin m, p i ≠ 2) →
  Function.Injective p →
  ∀ (wPos wNeg : ℤ), (wPos = 1 ∨ wPos = -1) → (wNeg = 1 ∨ wNeg = -1) →
    ∀ (a2Pos a2Neg : ℕ) (a : Fin m → ℕ),
      let wTwist : Bool → ℕ → ℤ := fun σ q =>
        let flipF : Bool := xor σ (q % 4 = 3)
        let wF : ℤ := if flipF then wNeg else wPos
        let a2F : ℕ := if flipF then a2Neg else a2Pos
        let δ : ℤ := (-1 : ℤ) ^ ((q - 1) / 2)
        let qstar : ℤ := δ * (q : ℤ)
        let chi2 : ℤ := if q % 8 = 3 ∨ q % 8 = 5 then -1 else 1
        wF * chi2 ^ a2F *
          Finset.univ.prod (fun i : Fin m => (@legendreSym (p i) ⟨hp i⟩ qstar) ^ (a i)) *
          δ ^ g
      (∀ (q : ℕ) [Fact (Nat.Prime q)], q ≠ 2 → (∀ i : Fin m, q ≠ p i) →
        let qstar : ℤ := (-1 : ℤ) ^ ((q - 1) / 2) * (q : ℤ)
        ∀ i : Fin m, @legendreSym (p i) ⟨hp i⟩ qstar = @legendreSym q _ (p i : ℤ)) ∧
      (∀ (σ₁ σ₂ : Bool) (q₁ q₂ : ℕ),
        Nat.Prime q₁ → q₁ ≠ 2 → (∀ i : Fin m, q₁ ≠ p i) →
        Nat.Prime q₂ → q₂ ≠ 2 → (∀ i : Fin m, q₂ ≠ p i) →
        σ₂ = !σ₁ →
        let d₁ : ℤ := (if σ₁ then -1 else 1) * (q₁ : ℤ)
        let d₂ : ℤ := (if σ₂ then -1 else 1) * (q₂ : ℤ)
        (d₁ : ZMod 8) = (d₂ : ZMod 8) →
        (∀ i : Fin m, @legendreSym (p i) ⟨hp i⟩ d₁ = @legendreSym (p i) ⟨hp i⟩ d₂) →
        wTwist σ₂ q₂ = (-1 : ℤ) ^ g * wTwist σ₁ q₁) ∧
      (∀ (σ : Bool) (q₁ q₂ : ℕ) (i₀ : Fin m),
        Nat.Prime q₁ → q₁ ≠ 2 → (∀ i : Fin m, q₁ ≠ p i) →
        Nat.Prime q₂ → q₂ ≠ 2 → (∀ i : Fin m, q₂ ≠ p i) →
        let d₁ : ℤ := (if σ then -1 else 1) * (q₁ : ℤ)
        let d₂ : ℤ := (if σ then -1 else 1) * (q₂ : ℤ)
        (d₁ : ZMod 8) = (d₂ : ZMod 8) →
        (∀ i : Fin m, i ≠ i₀ → @legendreSym (p i) ⟨hp i⟩ d₁ = @legendreSym (p i) ⟨hp i⟩ d₂) →
        @legendreSym (p i₀) ⟨hp i₀⟩ d₂ = -@legendreSym (p i₀) ⟨hp i₀⟩ d₁ →
        wTwist σ q₂ = (-1 : ℤ) ^ (a i₀) * wTwist σ q₁))) := by
  exact E8.finish E8.alternating
