import Mathlib
import Conjectures.Langlands.GlnSatakeMacdonaldCasselmanShalika.Foundation
import Conjectures.Langlands.GlnAdelicHnAndCuspFiniteness.Lattices

/- A counting proof of adelic duality, using the same two lattice
   bounds in both directions. -/
namespace GlobalGL
noncomputable section
variable {A F : Type} [CommRing A] [Field F] {O : Subring A} {δ : F →+* A}

def Tube (O : Subring A) (d : Aˣ) : AddSubgroup A where
 /- elements -/carrier := {x | d.inv * x ∈ O}
 /- zero     -/zero_mem' := by simp
 /- addition -/add_mem' := fun {x y} hx hy => show d.inv * (x+y) ∈ O by rw [mul_add];exact O.add_mem hx hy
 /- negation -/neg_mem' := fun {x} hx => show d.inv * (-x) ∈ O by rw [mul_neg];exact O.neg_mem hx

theorem tub {d : Aˣ} {x : A} : x ∈ Tube O d ↔ ∃ y ∈ O, x = d.val*y := by
  constructor
  · exact fun h => ⟨d.inv*x,h,by rw [← mul_assoc,d.val_inv,one_mul]⟩
  rintro ⟨y,hy,rfl⟩
  change d.inv * (d.val * y) ∈ O
  rwa [← mul_assoc,d.inv_val,one_mul]

theorem tin (d : Aˣ) {x : A} (h : x ∈ O) : d.val * x ∈ Tube O d := tub.mpr ⟨_,h,rfl⟩

structure Lattice (O : Subring A) (δ : F →+* A) where
  clear : ∀ x, ∃ d : Aˣ, d.val ∈ O ∧ d.val*x ∈ O
  coding : AdelicHN.finiteCoding O
  cover : Aˣ
  approx : ∀ x : A, ∃ a : F, x - δ a ∈ Tube O cover
  separation : ∃ d : Aˣ, ∀ a : F, δ a ∈ Tube O d → a = 0
  proper : ∃ d : Aˣ, d.val ∈ O ∧ d.inv ∉ O

def period (O : Subring A) (δ : F →+* A) (d : Aˣ) :=
  δ.toAddMonoidHom.range ⊔ Tube O d

abbrev PQ (O : Subring A) (δ : F →+* A) (d : Aˣ) := A ⧸ period O δ d

theorem peq {x y : A} {d : Aˣ} :
    (x : PQ O δ d) = (y : PQ O δ d) ↔ ∃ a : F, x-y-δ a ∈ Tube O d := by
  rw [QuotientAddGroup.eq_iff_sub_mem]
  constructor
  · intro h
    obtain ⟨_,⟨a,rfl⟩,z,hz,e⟩ := AddSubgroup.mem_sup.mp h
    refine ⟨a,?_⟩
    change δ a + z = x - y at e
    rwa [← e,add_sub_cancel_left]
  rintro ⟨a,ha⟩
  exact AddSubgroup.mem_sup.mpr ⟨δ a,⟨a,rfl⟩,_,ha,by abel⟩

namespace Lattice
variable (L : Lattice O δ)
include L

theorem clear_many {ι : Type} [Finite ι] (x : ι → A) :
    ∃ d : Aˣ, d.val ∈ O ∧ ∀ i, d.val * x i ∈ O := by
  classical
  let _ := Fintype.ofFinite ι
  choose c hc h using fun i => L.clear (x i)
  let b := fun T : Finset ι => ∏ i ∈ T, c i
  have hb (T) : (b T).val ∈ O := by
    simp only [b,Units.coe_prod]
    exact O.prod_mem fun i _ => hc i
  refine ⟨_,hb Finset.univ,fun i => ?_⟩
  have e : b Finset.univ = b (Finset.univ.erase i) * c i :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ _)).symm
  rw [e,Units.val_mul,mul_assoc]
  exact O.mul_mem (hb _) (h i)

theorem meet (a b : Aˣ) : ∃ c : Aˣ, Tube O c ≤ Tube O a ∧ Tube O c ≤ Tube O b := by
  obtain ⟨d,hd,h⟩ := L.clear (b.inv*a.val)
  refine ⟨a*d,fun x hx => ?_,fun x hx => ?_⟩
  · obtain ⟨y,hy,rfl⟩ := tub.mp hx
    exact tub.mpr ⟨_,O.mul_mem hd hy,mul_assoc _ _ _⟩
  obtain ⟨y,hy,rfl⟩ := tub.mp hx
  change b.inv * (a.val*d.val*y) ∈ O
  rw [show b.inv * (a.val*d.val*y) = d.val*(b.inv*a.val)*y by ring]
  exact O.mul_mem h hy

theorem codes (b d : Aˣ) :
    ∃ (T : Type) (_ : Finite T) (code : A → T), ∀ x y, x ∈ Tube O b → y ∈ Tube O b →
       code x = code y → x-y ∈ Tube O d := by
  obtain ⟨T,ht,c,h⟩ := L.coding (d.inv*b.val)
  refine ⟨T,ht,fun x => c (b.inv*x),fun x y hx hy e => ?_⟩
  have z := h (b.inv*x) (b.inv*y) hx hy e
  rw [← mul_sub,← mul_assoc,mul_assoc d.inv,b.val_inv,mul_one] at z
  exact z

theorem finitePQ (d : Aˣ) : Finite (PQ O δ d) := by
  choose a ha using fun x : PQ O δ d => L.approx x.out
  obtain ⟨T,hT,c,h⟩ := L.codes L.cover d
  refine Finite.of_injective (fun i => c (i.out - δ (a i))) ?_
  intro i j e
  have r := h _ _ (ha i) (ha j) e
  rw [← QuotientAddGroup.out_eq' i,← QuotientAddGroup.out_eq' j]
  exact peq.mpr ⟨a i-a j,by rw [map_sub,show i.out - j.out - (δ (a i) - δ (a j)) =
    i.out - δ (a i) - (j.out - δ (a j)) by abel];exact r⟩

theorem finite_slice (b : Aˣ) : Finite {a : F // δ a ∈ Tube O b} := by
  obtain ⟨d,hd⟩ := L.separation
  obtain ⟨T,hT,c,h⟩ := L.codes b d
  refine Finite.of_injective (fun i : {a : F // δ a ∈ Tube O b} => c (δ i)) ?_
  intro i j e
  exact Subtype.ext (sub_eq_zero.mp (hd _ (by rw [map_sub];exact h _ _ i.property j.property e)))

theorem character [Nontrivial A] :
    ∃ (ψ : AddChar A ℂ), (∀ a, ψ (δ a) = 1) ∧ (∃ d : Aˣ, ∀ y ∈ O, ψ (d.val*y) = 1) ∧ ψ ≠ 0 := by
  obtain ⟨t,ht⟩ := L.separation
  obtain ⟨b,hb,hb'⟩ := L.proper
  let c := t*b
  have h0 : (t.val : PQ O δ c) ≠ 0 := by
    intro e
    obtain ⟨a,ha⟩ := peq.mp (show (t.val : PQ O δ c) = ((0 : A) : PQ O δ c) from e)
    rw [sub_zero] at ha
    obtain ⟨y,hy,he⟩ := tub.mp ha
    have hz : a = 0 := ht a (tub.mpr ⟨_,O.sub_mem O.one_mem (O.mul_mem hb hy),by
      rw [mul_sub,mul_one,← mul_assoc]
      change t.val - δ a = t.val * b.val * y at he
      rw [← he,sub_sub_cancel]⟩)
    rw [hz,map_zero,sub_zero] at he
    apply hb'
    change t.val = t.val*b.val*y at he
    have h1 : (1 : A) = b.val*y := t.isUnit.mul_right_inj.mp (by rw [mul_one,← mul_assoc];exact he)
    have : b.inv = y := by calc
      b.inv = b.inv * 1 := (mul_one _).symm
      _ = y := by rw [h1,← mul_assoc,b.inv_val,one_mul]
    rwa [this]
  let _ := L.finitePQ c
  obtain ⟨χ,hχ⟩ := AddChar.exists_apply_ne_zero.mpr h0
  refine ⟨χ.compAddMonoidHom (QuotientAddGroup.mk' _),fun a => ?_,⟨c,fun y hy => ?_⟩,
    AddChar.ne_zero_iff.mpr ⟨_,hχ⟩⟩
  · change χ (δ a : PQ O δ c) = 1
    rw [(QuotientAddGroup.eq_zero_iff _).mpr (show δ a ∈ period O δ c from
      (show δ.toAddMonoidHom.range ≤ period O δ c from le_sup_left) (show δ a ∈ δ.toAddMonoidHom.range from ⟨a,rfl⟩)), χ.map_zero_eq_one]
  change χ ((c.val*y : A) : PQ O δ c) = 1
  rw [(QuotientAddGroup.eq_zero_iff _).mpr (show c.val*y ∈ period O δ c from
    (show Tube O c ≤ period O δ c from le_sup_right) (tin c hy)),χ.map_zero_eq_one]

end Lattice
end
end GlobalGL

namespace GlobalGL
noncomputable section
variable {A F : Type} [CommRing A] [Field F] {O : Subring A} {δ : F →+* A}

structure Rational (δ : F →+* A) (ψ : AddChar A ℂ) (d : Aˣ) (O : Subring A) : Prop where
  left : ∀ a, ψ (δ a) = 1
  ball : ∀ x ∈ Tube O d, ψ x = 1

theorem factored {X : Type} [AddCommGroup X] (H : AddSubgroup X)
    (ψ : AddChar X ℂ) (h : ∀ x ∈ H, ψ x = 1) :
    ∃ χ : AddChar (X ⧸ H) ℂ, ∀ x : X, χ x = ψ x := by
  let f := fun i : X ⧸ H => ψ i.out
  have hx (x : X) : f x = ψ x := by
    have hh := h _ (QuotientAddGroup.eq_iff_sub_mem.mp (QuotientAddGroup.out_eq' (x : X ⧸ H)))
    simp only [sub_eq_add_neg,ψ.map_add_eq_mul] at hh
    change ψ (x : X ⧸ H).out = _
    calc
      _ = (ψ (x : X ⧸ H).out * ψ (-x)) * ψ x := by
        rw [mul_assoc,← ψ.map_add_eq_mul,neg_add_cancel,ψ.map_zero_eq_one,mul_one]
      _ = _ := by rw [hh,one_mul]
  refine ⟨⟨f,(hx 0).trans ψ.map_zero_eq_one,?_⟩,hx⟩
  intro i j
  induction i using Quotient.inductionOn with
  | _ x =>
    induction j using Quotient.inductionOn with
    | _ y =>
      change f ((x+y : X) : X ⧸ H) = f x * f y
      rw [hx,hx,hx,ψ.map_add_eq_mul]

theorem Rational.factor {ψ : AddChar A ℂ} {d : Aˣ} (h : Rational δ ψ d O) :
    ∃ χ : AddChar (PQ O δ d) ℂ, ∀ x : A, χ x = ψ x := by
  apply factored
  intro x hx
  obtain ⟨_,⟨a,rfl⟩,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hx
  change ψ (δ a + y) = 1
  rw [ψ.map_add_eq_mul,h.left,h.ball _ hy,one_mul]

theorem shift_eq {χ ψ : AddChar A ℂ} (a b c d : F)
    (h : χ.mulShift (δ a) + ψ.mulShift (δ b) = χ.mulShift (δ c) + ψ.mulShift (δ d)) :
    χ.mulShift (δ (a-c)) = ψ.mulShift (δ (d-b)) := by
  have e (ξ : AddChar A ℂ) (x y : F) : ξ.mulShift (δ (x-y)) =
      ξ.mulShift (δ x) - ξ.mulShift (δ y) := by
    ext1 w
    simp only [AddChar.mulShift_apply,map_add,map_neg,add_mul,neg_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,
      AddChar.add_apply,AddChar.neg_apply,mul_neg]
  rw [e,e]
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (ψ.mulShift (δ d))];exact h)

theorem shift_injective (ψ : AddChar A ℂ) (hne : ψ ≠ 0) :
    Function.Injective (fun a => ψ.mulShift (δ a)) := by
  intro a b hab
  have h : ψ.mulShift (δ (a-b)) = 1 := by
    rw [map_sub,sub_eq_add_neg,← AddChar.mulShift_mul]
    change ψ.mulShift (δ a) * ψ.mulShift (-(δ b)) = 1
    rw [show ψ.mulShift (δ a) = ψ.mulShift (δ b) from hab,AddChar.mulShift_mul, add_neg_cancel,AddChar.mulShift_zero]
  by_contra hn
  exact hne ((ψ.mulShift_unit_eq_one_iff ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map δ)).mp h)

theorem recover {χ ψ : AddChar A ℂ} {a b : F} (hb : b ≠ 0)
    (h : χ.mulShift (δ a) = ψ.mulShift (δ b)) :
    ψ = χ.mulShift (δ (a/b)) := by
  have e := congrArg (fun ξ : AddChar A ℂ => ξ.mulShift (δ b⁻¹)) h
  simp only [AddChar.mulShift_mulShift,← map_mul,mul_inv_cancel₀ hb,map_one,AddChar.mulShift_one] at e
  rw [div_eq_mul_inv];exact e.symm

namespace Lattice
variable (L : Lattice O δ)
include L

theorem counting (d : Aˣ) :
    ∃ C : ℕ, ∀ (r : Aˣ), r.val ∈ O →
      Nat.card (PQ O δ (r*d)) ≤ Nat.card {a : F // r.val * δ a ∈ Tube O L.cover} * C := by
  classical
  obtain ⟨T,hT,c,h⟩ := L.codes L.cover d
  refine ⟨Nat.card T,fun r hr => ?_⟩
  let X := {a : F // r.val * δ a ∈ Tube O L.cover}
  let Y := PQ O δ (r*d)
  choose b hb using fun i : Y => L.approx i.out
  let x := fun i : Y => i.out - δ (b i)
  choose a ha using fun i : Y => L.approx (r.inv * x i)
  let y := fun i : Y => r.inv * x i - δ (a i)
  have eq (i : Y) : r.val * y i = x i - r.val * δ (a i) := by
    unfold y
    rw [mul_sub,← mul_assoc,r.val_inv,one_mul]
  have hi (i : Y) : r.val * δ (a i) ∈ Tube O L.cover := by
    have he := (Tube O L.cover).sub_mem (hb i) (show r.val * y i ∈ Tube O L.cover by
      change L.cover.inv * (r.val*y i) ∈ O
      rw [mul_left_comm]
      exact O.mul_mem hr (ha i))
    rw [eq] at he
    change x i - (x i - _) ∈ _ at he
    rwa [sub_sub_cancel] at he
  have hx : Finite X := by
    let _ := L.finite_slice (r⁻¹*L.cover)
    exact Finite.of_injective
      (fun i : X => (⟨i.val,show L.cover.inv * r.val * δ i.val ∈ O by
        rw [mul_assoc];exact i.property⟩ : {a : F // δ a ∈ Tube O (r⁻¹*L.cover)}))
      (fun _ _ e => Subtype.ext (congrArg (fun x : {a : F // δ a ∈ Tube O (r⁻¹*L.cover)} => x.val) e))
  let g : Y → X × T := fun i => (⟨a i,hi i⟩,c (y i))
  have inj : Function.Injective g := by
    intro i j he
    have e : a i = a j := congrArg (fun z : X × T => z.1.val) he
    have hy : y i - y j ∈ Tube O d := h _ _ (ha i) (ha j) (congrArg Prod.snd he)
    have hz : r.val * (y i - y j) ∈ Tube O (r*d) := by
      obtain ⟨z,hz,heq⟩ := tub.mp hy
      exact tub.mpr ⟨z,hz,by rw [heq,Units.val_mul,mul_assoc]⟩
    rw [mul_sub,eq,eq,e,sub_sub_sub_cancel_right] at hz
    rw [← QuotientAddGroup.out_eq' i,← QuotientAddGroup.out_eq' j]
    refine peq.mpr ⟨b i-b j,?_⟩
    rw [map_sub,show i.out-j.out-(δ (b i)-δ (b j)) = x i - x j by unfold x;abel]
    exact hz
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ inj

theorem line [Infinite F] {χ ψ : AddChar A ℂ} (hn : χ ≠ 0)
    {a b : Aˣ} (hχ : Rational δ χ a O) (hψ : Rational δ ψ b O) :
    ∃ z : F, ψ = χ.mulShift (δ z) := by
  classical
  obtain ⟨u,hu,hv⟩ := L.meet a b
  let d := u*L.cover⁻¹
  obtain ⟨C,hC⟩ := L.counting d
  let w : Fin (C+1) ↪ F := (Fin.valEmbedding).trans (Infinite.natEmbedding F)
  obtain ⟨r,hr,hw⟩ := L.clear_many (fun i => L.cover.inv * δ (w i))
  let X := {a : F // r.val * δ a ∈ Tube O L.cover}
  let Y := PQ O δ (r*d)
  have hf : Finite X := by
    let _ := L.finite_slice (r⁻¹*L.cover)
    exact Finite.of_injective
      (fun i : X => (⟨i.val,show L.cover.inv * r.val * δ i.val ∈ O by
        rw [mul_assoc];exact i.property⟩ : {a : F // δ a ∈ Tube O (r⁻¹*L.cover)}))
      (fun _ _ e => Subtype.ext (congrArg (fun x : {a : F // δ a ∈ Tube O (r⁻¹*L.cover)} => x.val) e))
  have hnX : Nonempty X := ⟨⟨0,by simp⟩⟩
  have hy : Finite Y := L.finitePQ _
  let _ := Fintype.ofFinite Y
  let f := fun i : X × Fin (C+1) => χ.mulShift (δ i.1.val) + ψ.mulShift (δ (w i.2))
  have rat (i : X × Fin (C+1)) : Rational δ (f i) (r*d) O := by
    constructor
    · intro v
      simp only [f,AddChar.add_apply,AddChar.mulShift_apply,← map_mul,hχ.left,hψ.left,one_mul]
    intro x hx
    have aux (z : F) (hz : r.val * δ z ∈ Tube O L.cover) : δ z * x ∈ Tube O u := by
      obtain ⟨y,hy,e⟩ := tub.mp hx
      exact tub.mpr ⟨_,O.mul_mem (show L.cover.inv*(r.val*δ z) ∈ O from hz) hy,by
        rw [e,Units.val_mul,show d.val = u.val * L.cover.inv from rfl];ring⟩
    have hz : r.val * δ (w i.2) ∈ Tube O L.cover := by
      change L.cover.inv * (r.val * δ (w i.2)) ∈ O
      rw [mul_left_comm];exact hw i.2
    exact (congrArg₂ (· * ·) (hχ.ball _ (hu (aux _ i.1.property))) (hψ.ball _ (hv (aux _ hz)))).trans (one_mul _)
  choose g hg using fun i => (rat i).factor
  by_contra no
  have inj : Function.Injective g := by
    intro i j e
    have h : f i = f j := by ext1 x;rw [← hg,← hg,e]
    have he : i.2 = j.2 := by
      by_contra ne
      exact no ⟨_,recover (sub_ne_zero.mpr (w.injective.ne (Ne.symm ne))) (shift_eq _ _ _ _ h)⟩
    refine Prod.ext (Subtype.ext (shift_injective (δ := δ) χ hn ?_)) he
    unfold f at h
    rw [he] at h
    exact add_right_cancel h
  have bound : Nat.card X * (C+1) ≤ Nat.card X * C := by
    have c := Nat.card_le_card_of_injective g inj
    rw [Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card (α := AddChar Y ℂ),AddChar.card_eq] at c
    exact c.trans (by rw [← Nat.card_eq_fintype_card];exact hC r hr)
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self C) Nat.card_pos)) bound

end Lattice
end
end GlobalGL


namespace GlobalGL
noncomputable section
open AdelicHN IsDedekindDomain WithZero
variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]

theorem principal_bound (a : F) (ha : a ≠ 0) (w : HeightOneSpectrum R → ℕ) (m : ℤ)
    (h : ∀ v : HeightOneSpectrum R, Valued.v (algebraMap F (v.adicCompletion F) a) ≤ exp m) :
    ∀ v, (w v : ℤ) * princ a v ≤ (w v : ℤ)*m := by
  intro v
  refine mul_le_mul_of_nonneg_left ?_ (by simp)
  exact (log_le_iff_le_exp (Valued.v.ne_zero_iff.mpr ((map_ne_zero (algebraMap F (v.adicCompletion F))).mpr ha))).mpr (h v)

theorem separation [Finite (HeightOneSpectrum S)]
    {w : HeightOneSpectrum R → ℕ} {v : HeightOneSpectrum S → ℕ} (hp : ProductFormula w v F)
    (hv : 0 < delta v) {t : (Adele R S F)ˣ} (ht : uniformScale t) :
    ∀ a : F, diag R S a ∈ Tube (integers R S F) t → a = 0 := by
  classical
  intro a h
  obtain ⟨z,hz,e⟩ := tub.mp h
  by_contra ha
  have hf : total w a ≤ 0 := by
    have hc : ∀ p : HeightOneSpectrum R,
        Valued.v (algebraMap F (p.adicCompletion F) a) ≤ exp 0 := by
      intro p
      change Valued.v (placeFin p (diag R S a)) ≤ _
      rw [e,map_mul,ht.1,one_mul,exp_zero]
      exact hz.1 p
    exact tsum_nonpos (fun p => by simpa only [mul_zero] using principal_bound a ha w 0 hc p)
  have hi : total v a ≤ -(delta v) := by
    have hc : ∀ p : HeightOneSpectrum S,
        Valued.v (algebraMap F (p.adicCompletion F) a) ≤ exp (-1) := by
      intro p
      change Valued.v (placeInf p (diag R S a)) ≤ _
      rw [e,map_mul,map_mul,ht.2]
      exact mul_le_of_le_one_right zero_le (hz.2 p)
    let _ := Fintype.ofFinite (HeightOneSpectrum S)
    rw [total,delta,tsum_fintype,tsum_fintype,← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun p _ => by simpa using principal_bound a ha v (-1) hc p
  linarith [hp _ ha]

theorem integral_clear (x : Adele R S F) :
    ∃ d : (Adele R S F)ˣ, d.val ∈ integers R S F ∧ d.val*x ∈ integers R S F := by
  let g : Matrix.GeneralLinearGroup (Fin 2) (Adele R S F) :=
    ⟨Matrix.transvection 0 1 x,Matrix.transvection 0 1 (-x),
      by rw [Matrix.transvection_mul_transvection_same (0 : Fin 2) 1 (by decide),add_neg_cancel,Matrix.transvection_zero],
      by rw [Matrix.transvection_mul_transvection_same (0 : Fin 2) 1 (by decide),neg_add_cancel,Matrix.transvection_zero]⟩
  obtain ⟨d,hd,_⟩ := ad_denominators (R := R) (S := S) (F := F) 2 g
  refine ⟨d,?_,?_⟩
  · simpa [Matrix.smul_apply,g,Matrix.transvection,Matrix.one_apply,Matrix.single_apply] using hd 0 0
  · simpa [Matrix.smul_apply,g,Matrix.transvection,Matrix.one_apply,Matrix.single_apply] using hd 0 1

theorem adeleLattice [Finite (HeightOneSpectrum S)]
    {w : HeightOneSpectrum R → ℕ} {v : HeightOneSpectrum S → ℕ} (hp : ProductFormula w v F)
    (hv : 0 < delta v) (hf : finiteResidues R) (hi : finiteResidues S)
    (hs : partProperty R S F) :
    Nonempty (Lattice (integers R S F) (diag R S)) := by
  obtain ⟨t,ht⟩ := uniformScale_exists (R := R) (S := S) (F := F)
  obtain ⟨N,_,h⟩ := scale_approx hs ht 1
  let z := (t^(N+1) : (Adele R S F)ˣ)
  have sep := separation hp hv ht
  refine ⟨⟨integral_clear,ad_coding hf hi,z⁻¹,?_,⟨t,sep⟩,⟨t,?_,?_⟩⟩⟩
  · intro x
    obtain ⟨a,y,hy,e⟩ := h (N+1) (by omega) x
    refine ⟨a,?_⟩
    change z.val * (x-diag R S a) ∈ integers R S F
    rw [mul_comm,e,Units.val_one,one_mul]
    exact hy
  · rw [mem_integers]
    exact ⟨fun p => by rw [ht.1,map_one], fun p => by rw [ht.2,← exp_zero];exact exp_le_exp.mpr (by decide)⟩
  intro h
  exact one_ne_zero (sep 1 (by change t.inv * diag R S 1 ∈ integers R S F;rwa [map_one,mul_one]))

end
end GlobalGL

namespace GlobalGL
noncomputable section
open Filter
variable {G : Type} [Group G]

structure Mean (G : Type) [Group G] (P : G → Prop) where
  ev : (G → ℂ) →ₗ[ℂ] ℂ
  norm : ev (fun _ => 1) = 1
  supp : ∀ f g, (∀ x, P x → f x = g x) → ev f = ev g
  right : ∀ f h, P h → ev (fun x => f (x*h)) = ev f

namespace Mean
variable {P Q R : G → Prop}

def trivial (G : Type) [Group G] : Mean G (fun x => x = 1) where
  ev := LinearMap.proj 1
  norm := rfl
  supp f g h := h _ rfl
  right f _ h := by rw [h];simp

theorem const (μ : Mean G P) (c : ℂ) : μ.ev (fun _ => c) = c := by
  rw [show (fun _ : G => c) = c • (fun _ : G => (1 : ℂ)) by ext;simp,
      map_smul,μ.norm,smul_eq_mul,mul_one]

def replace (μ : Mean G P) (h : ∀ g, P g ↔ Q g) : Mean G Q where
  ev := μ.ev
  norm := μ.norm
  supp f g he := μ.supp f g fun x hx => he x ((h x).mp hx)
  right f g hg := μ.right f g ((h g).mpr hg)

def conj (μ : Mean G P) (g : G) (h : ∀ x, P (g*x*g⁻¹) ↔ P x) : Mean G P where
  ev := μ.ev.comp (LinearMap.funLeft ℂ ℂ (fun x => g*x*g⁻¹))
  norm := μ.norm
  supp f z e := μ.supp _ _ fun x hx => e _ ((h x).mpr hx)
  right f a ha := by
    change μ.ev (fun x => f (g*x*g⁻¹*a)) = μ.ev (fun x => f (g*x*g⁻¹))
    have h' : P (g⁻¹*a*g) := (h _).mp (by convert ha using 1;group)
    simpa only [show (fun x => f (g*(x*(g⁻¹*a*g))*g⁻¹)) =
        fun x => f (g*x*g⁻¹*a) by funext x;congr 1;group]
      using μ.right (fun x => f (g*x*g⁻¹)) _ h'

def fold (μ : Mean G P) (ν : Mean G Q) : (G → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ν.ev (fun y => μ.ev (fun x => f (x*y)))
  map_add' f g := by
    simp only [Pi.add_apply]
    change ν.ev (fun y => μ.ev ((fun x => f (x*y)) + (fun x => g (x*y)))) = _
    simp only [map_add]
    exact map_add ν.ev (fun y => μ.ev fun x => f (x*y)) (fun y => μ.ev fun x => g (x*y))
  map_smul' c f := by
    simp only [Pi.smul_apply,RingHom.id_apply]
    change ν.ev (fun y => μ.ev (c • (fun x => f (x*y)))) = _
    simp only [map_smul]
    exact map_smul ν.ev c (fun y => μ.ev fun x => f (x*y))

def refineMean (μ : Mean G P) (ν : Mean G Q)
    (join : ∀ x y, P x → Q y → Q (x*y)) : Mean G Q where
  ev := μ.fold ν
  norm := by change ν.ev (fun _ => μ.ev (fun _ => 1)) = _; rw [μ.norm,ν.norm]
  supp f g he := ν.supp _ _ fun y hy => μ.supp _ _ fun x hx => he _ (join _ _ hx hy)
  right f a ha := by
    change ν.ev (fun y => μ.ev fun x => f (x*y*a)) = ν.ev (fun y => μ.ev fun x => f (x*y))
    simpa only [mul_assoc] using ν.right (fun y => μ.ev fun x => f (x*y)) a ha

def join (μ : Mean G P) (ν : Mean G Q)
    (closed : ∀ x y, P x → Q y → R (x*y))
    (split : ∀ a, R a → ∃ x y, P x ∧ Q y ∧ a = x*y)
    (normal : ∀ x y, P x → Q y → P (y*x*y⁻¹)) : Mean G R where
  ev := μ.fold ν
  norm := by change ν.ev (fun _ => μ.ev (fun _ => 1)) = _;rw [μ.norm,ν.norm]
  supp f g he := ν.supp _ _ fun y hy => μ.supp _ _ fun x hx => he _ (closed _ _ hx hy)
  right f a ha := by
    obtain ⟨v,w,hv,hw,rfl⟩ := split a ha
    change ν.ev (fun y => μ.ev fun x => f (x*y*(v*w))) = ν.ev (fun y => μ.ev fun x => f (x*y))
    refine Eq.trans ?_ (ν.right (fun y => μ.ev fun x => f (x*y)) w hw)
    apply ν.supp
    intro y hy
    refine Eq.trans ?_ (μ.right (fun x => f (x*(y*w))) _ (normal _ _ hv hy))
    congr 1
    funext x
    congr 1
    group

theorem abelian (k : Type) [Field k] [Fintype k] {X : Type} [AddCommGroup X] [Module k X]
    (t : X → G) (ht : ∀ x y, t (x+y) = t x * t y) :
    Nonempty (Mean G (fun g => ∃ x, t x = g)) := by
  classical
  let D := fun s : Finset X => Submodule.span k (s : Set X)
  have hfin (s) : Finite (D s) := by
    have : Module.Finite k (D s) := Module.Finite.span_of_finite _ (Finset.finite_toSet s)
    exact Module.finite_of_finite k
  letI (s : Finset X) : Fintype (D s) := Fintype.ofFinite (D s)
  let avg (f : G → ℂ) (s : Finset X) :=
    (Fintype.card (D s) : ℂ)⁻¹ * ∑ x : D s, f (t x)
  let φ : (G → ℂ) →ₗ[ℂ] Germ (atTop : Filter (Finset X)) ℂ :=
    { toFun := fun f => ↑(avg f)
      map_add' := fun f g => by
        have e : avg (f+g) = avg f + avg g := by funext s;simp [avg,Finset.sum_add_distrib,mul_add]
        rw [e,Germ.coe_add]
      map_smul' := fun c f => by
        have e : avg (c • f) = c • avg f := by
          funext s
          simp only [avg,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
          ring
        rw [e,Germ.coe_smul];rfl }
  have h1 : φ (fun _ => 1) = 1 := by
    have e : avg (fun _ => 1) = 1 := by funext s;simp [avg,Fintype.card_ne_zero]
    change (↑(avg (fun _ => 1)) : Germ (atTop : Filter (Finset X)) ℂ) = _
    rw [e,Germ.coe_one]
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one ℂ
    (one_ne_zero : (1 : Germ (atTop : Filter (Finset X)) ℂ) ≠ 0)
  refine ⟨⟨L.comp φ,by rw [LinearMap.comp_apply,h1,hL],?_,?_⟩⟩
  · intro f g h
    have e : avg f = avg g := by
      funext s
      unfold avg
      congr 1
      exact Finset.sum_congr rfl (fun x _ => h _ ⟨x,rfl⟩)
    apply congrArg L
    change (↑(avg f) : Germ (atTop : Filter (Finset X)) ℂ) = ↑(avg g)
    rw [e]
  intro f g hg
  obtain ⟨a,rfl⟩ := hg
  apply congrArg L
  apply Germ.coe_eq.mpr
  filter_upwards [eventually_ge_atTop ({a} : Finset X)] with s hs
  let u : D s := ⟨a,Submodule.subset_span (Finset.singleton_subset_iff.mp hs)⟩
  change avg (fun g => f (g*t a)) s = avg f s
  unfold avg
  apply congrArg
  exact Fintype.sum_equiv (Equiv.addRight u) _ _ (fun i => congrArg f (ht i a).symm)

end Mean
end
end GlobalGL

noncomputable section
namespace GlobalGL.Local
open LanglandsAutomorphic.GodementJacquetCS
open LanglandsAutomorphic.GodementJacquetCS.Whittaker
variable {F : Type} [Field F] {O : Subring F} {π : F} {n q : ℕ} {lift : Fin q → F}
    {ψ : F → ℂ} {W V : GroupOf n F → ℂ}

def Joint (O : Subring F) {π : F} (hπ : π ≠ 0) (e : ℕ → ℂ) (W : GroupOf n F → ℂ) :=
  ∀ r, 1 ≤ r → r ≤ n → ∀ g,
    operator O (torus hπ (column (front n r))) W g = e r * W g

theorem determine (hn : n ≠ 0) (hπ : π ≠ 0) (D : Residues O π lift) (hd : discrete O π)
    (triv : ∀ x ∈ O, ψ x = 1) (det : ∃ x ∈ O, ψ (x*π⁻¹) ≠ 1)
    {Q : ℂ} (hq : Q ^ 2 = q) (hq' : Q ≠ 0)
    {e : ℕ → ℂ} (he : e n ≠ 0)
    (hW : Spherical O ψ W) (hV : Spherical O ψ V) (lw : Joint O hπ e W)
    (lv : Joint O hπ e V) (h : W 1 = V 1) : W = V := by
  let f := fun (T : GroupOf n F → ℂ) (μ : Fin n → ℤ) => T (torus hπ μ) / CS.halfModulus Q μ
  let a := fun r => e r / Q ^ (r * (n-r))
  have ha : a n ≠ 0 := div_ne_zero he (pow_ne_zero _ hq')
  have heq (T : GroupOf n F → ℂ) : CS.twist Q (f T) = fun μ => T (torus hπ μ) := by
    funext μ
    exact mul_div_cancel₀ _ (CS.halfModulus_ne hq' μ)
  have hz (T : GroupOf n F → ℂ) (ht : Spherical O ψ T) (μ) (hbad : ¬Antitone μ) :
      f T μ = 0 := by unfold f;rw [support hπ D.uniformizer det ht μ hbad,zero_div]
  have hr (T : GroupOf n F → ℂ) (ht : Spherical O ψ T) (lt : Joint O hπ e T)
      (μ) (hm : Antitone μ) (r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) :
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        f T (fun i => μ i + if i ∈ S then 1 else 0)) = a r * f T μ := by
    apply (CS.eigen_iff hq' _ _ _ _).mp
    rw [heq,← radial_operator hπ D hrn triv ht hq hm,lt r hr hrn]
    unfold a
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hq')]
  have h0 : f W 0 = f V 0 := by simp only [f,torus_zero,h]
  have hh := CS.unique hn ha (hz W hW) (hz V hV) (hr W hW lw) (hr V hV lv) h0
  apply ext_torus hπ D.uniformizer D.nonunit hd hW hV
  intro μ
  exact congrFun ((heq W).symm.trans ((congrArg (CS.twist Q) hh).trans (heq V))) μ

theorem proportional (hn : n ≠ 0) (hπ : π ≠ 0) (D : Residues O π lift) (hd : discrete O π)
    (triv : ∀ x ∈ O, ψ x = 1) (det : ∃ x ∈ O, ψ (x*π⁻¹) ≠ 1)
    {Q : ℂ} (hq : Q ^ 2 = q) (hq' : Q ≠ 0)
    {e : ℕ → ℂ} (he : e n ≠ 0)
    (hW : Spherical O ψ W) (hV : Spherical O ψ V) (lw : Joint O hπ e W)
    (lv : Joint O hπ e V) (x y : GroupOf n F) :
    V x * W y = W x * V y := by
  have scaled (T : GroupOf n F → ℂ) (c : ℂ) (ht : Spherical O ψ T)
      (lt : Joint O hπ e T) : Spherical O ψ (c • T) ∧ Joint O hπ e (c • T) := by
    refine ⟨⟨fun g k hk => by simp only [Pi.smul_apply,ht.right _ _ hk],
      fun u g hu => by simp only [Pi.smul_apply,ht.left _ _ hu,smul_eq_mul,mul_left_comm c]⟩,?_⟩
    intro r hr h' g
    let E := Equiv.ofBijective _ (toFiber_bijective hπ D h')
    let _ := Fintype.ofEquiv _ E
    have h' := lt r hr h' g
    simp only [operator,finsum_eq_sum_of_fintype,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum] at h' ⊢
    rw [h',mul_left_comm]
  have zero (T : GroupOf n F → ℂ) (ht : Spherical O ψ T) (lt : Joint O hπ e T)
      (h0 : T 1 = 0) : T = 0 := by
    obtain ⟨s,l⟩ := scaled T 0 ht lt
    rw [zero_smul] at s l
    exact determine hn hπ D hd triv det hq hq' he ht s lt l h0
  by_cases hw : W 1 = 0
  · rw [zero W hW lw hw];simp
  obtain ⟨s,l⟩ := scaled W (V 1 / W 1) hW lw
  have hh : V = (V 1 / W 1) • W := determine hn hπ D hd triv det hq hq' he hV s lv l
    (by rw [Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hw])
  conv_lhs => lhs;rw [hh]
  conv_rhs => rhs;rw [hh]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

end GlobalGL.Local
end

namespace GlobalGL
noncomputable section

variable {A F : Type} [CommRing A] [Field F] {O : Subring A} {δ : F →+* A}
  {ι : Type} [Fintype ι]

theorem sum_char (ψ : AddChar A ℂ) (x : ι → A) :
    ψ (∑ i, x i) = ∏ i, ψ (x i) := by
  classical
  suffices ∀ T : Finset ι, ψ (∑ i ∈ T, x i) = ∏ i ∈ T, ψ (x i) from this _
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.prod_insert ha,ψ.map_add_eq_mul,ih]

theorem sum_char_single {X : Type} [AddCommGroup X] [DecidableEq ι]
    (ψ : AddChar (ι → X) ℂ) (x : ι → X) :
    ψ x = ∏ i, ψ (Pi.single i (x i)) := by
  have h : (∑ i, Pi.single i (x i)) = x := by
    funext i
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single i,Pi.single_eq_same]
    · exact fun j _ hj => Pi.single_eq_of_ne hj.symm _
    simp
  have aux (T : Finset ι) : ψ (∑ i ∈ T, Pi.single i (x i)) =
      ∏ i ∈ T, ψ (Pi.single i (x i)) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha,Finset.prod_insert ha,ψ.map_add_eq_mul,ih]
  exact (congrArg ψ h.symm).trans (aux _)

theorem Lattice.vector_character [Infinite F] (L : Lattice O δ) {ψ : AddChar A ℂ}
    (hn : ψ ≠ 0) {a : Aˣ} (hψ : Rational δ ψ a O)
    (d : Aˣ) (χ : AddChar (ι → PQ O δ d) ℂ) :
    ∃ z : ι → F, ∀ y : ι → A, χ (fun i => (y i : PQ O δ d)) = ψ (∑ i, δ (z i) * y i) := by
  classical
  let X := PQ O δ d
  let p := QuotientAddGroup.mk' (period O δ d)
  let f (i : ι) := χ.compAddMonoidHom ((AddMonoidHom.single (fun _ : ι => X) i).comp p)
  have rat (i : ι) : Rational δ (f i) d O := by
    have aux (v : A) (h : v ∈ period O δ d) : f i v = 1 := by
      have h0 : p v = 0 := (QuotientAddGroup.eq_zero_iff _).mpr h
      simp only [f,AddChar.compAddMonoidHom_apply,AddMonoidHom.comp_apply,h0,map_zero,AddChar.map_zero_eq_one]
    exact ⟨fun x => aux _ ((show δ.toAddMonoidHom.range ≤ period O δ d from le_sup_left)
      (show δ x ∈ δ.toAddMonoidHom.range from ⟨x,rfl⟩)),
      fun x hx => aux _ ((show Tube O d ≤ period O δ d from le_sup_right) hx)⟩
  choose z hz using fun i => L.line hn hψ (rat i)
  refine ⟨z,fun y => ?_⟩
  rw [sum_char_single χ,sum_char]
  exact Finset.prod_congr rfl fun i _ => DFunLike.congr_fun (hz i) (y i)

theorem fourier_nonzero {X : Type} [AddCommGroup X] [Fintype X] (f : X → ℂ)
    (h : f 0 ≠ 0) : ∃ χ : AddChar X ℂ, ∑ x, f x * star (χ x) ≠ 0 := by
  classical
  by_contra! no
  have hh : ∑ χ : AddChar X ℂ, ∑ x, f x * star (χ x) = 0 :=
    Finset.sum_eq_zero fun i _ => no i
  rw [Finset.sum_comm] at hh
  simp only [← Finset.mul_sum,← star_sum,AddChar.sum_apply_eq_ite] at hh
  rw [Finset.sum_eq_single 0] at hh
  · simpa [h,Fintype.card_ne_zero] using hh
  · intro x _ hx; simp [hx]
  · simp

theorem Lattice.full_fourier [Infinite F] (L : Lattice O δ) {ψ : AddChar A ℂ} (hn : ψ ≠ 0)
    {a : Aˣ} (hψ : Rational δ ψ a O)
    (d : Aˣ) (f : (ι → A) → ℂ) (hf : f 0 ≠ 0)
    (hper : ∀ x y : ι → A, (∀ i, x i - y i ∈ period O δ d) → f x = f y)
    (M : ((ι → A) → ℂ) →ₗ[ℂ] ℂ) (hM : M (fun _ => 1) = 1)
    (hinv : ∀ (g : (ι → A) → ℂ) x, M (fun y => g (y+x)) = M g) :
    ∃ z : ι → F, M (fun y => f y * star (ψ (∑ i, δ (z i) * y i))) ≠ 0 := by
  classical
  let X := ι → PQ O δ d
  let _ := L.finitePQ d
  let _ := Fintype.ofFinite X
  let r := fun x : X => fun i => (x i).out
  let p := fun y : ι → A => fun i => (y i : PQ O δ d)
  have hr (x) : p (r x) = x := funext fun i => QuotientAddGroup.out_eq' (x i)
  have h (y) : f (r (p y)) = f y :=
    hper _ _ (fun i => QuotientAddGroup.eq_iff_sub_mem.mp (congrFun (hr (p y)) i))
  have h0 : (f ∘ r) 0 ≠ 0 := by change f (r (p 0)) ≠ 0;rw [h];exact hf
  obtain ⟨χ,hχ⟩ := fourier_nonzero (f ∘ r) h0
  obtain ⟨z,hz⟩ := L.vector_character hn hψ d χ
  let g (x : X) := f (r x) * star (χ x)
  let B (x : X) := fun y => g (p (y + r x))
  have hb : (∑ x, B x) = fun _ => ∑ x, g x := by
    funext y
    rw [Finset.sum_apply]
    apply Fintype.sum_equiv (Equiv.addLeft (p y))
    intro x
    unfold B
    rw [show p (y+r x) = p y+p (r x) from rfl,hr];rfl
  refine ⟨z,fun e => hχ ?_⟩
  have eg : M (g ∘ p) = 0 := by
    rw [show (g ∘ p) = fun y => f y * star (ψ (∑ i, δ (z i) * y i)) by
      funext y;unfold Function.comp g;rw [h,hz],e]
  have hsum : M (∑ x, B x) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => (hinv (g ∘ p) (r i)).trans eg
  rw [hb,show (fun _ : ι → A => ∑ x, g x) = (∑ x, g x) • (fun _ => (1 : ℂ)) by ext;simp,
    map_smul,hM,smul_eq_mul,mul_one] at hsum
  exact hsum

end
end GlobalGL


/- The useful form of multiplicity one compares the two Whittaker functions
on one mirabolic subgroup. Each step extends a zero on the difference
by one row, keeping the value at the identity nonzero. -/
namespace GlobalGL
noncomputable section

variable {G : Type} [Group G]

def right (a : G) (f : G → ℂ) (x : G) := f (x*a)

def Stable (V : Submodule ℂ (G → ℂ)) := ∀ a, ∀ f ∈ V, right a f ∈ V

def Simple (V : Submodule ℂ (G → ℂ)) :=
  Nontrivial V ∧ ∀ U : Submodule ℂ (G → ℂ), U ≤ V → Stable U → U = ⊥ ∨ U = V

theorem intersect {V U : Submodule ℂ (G → ℂ)}
    (sv : Stable V) (su : Stable U) (iv : Simple V) (iu : Simple U)
    {f : G → ℂ} (v : f ∈ V) (u : f ∈ U) (h : f ≠ 0) : V = U := by
  have h₀ : V ⊓ U ≠ ⊥ := fun e => h (show f ∈ (⊥ : Submodule ℂ (G → ℂ)) from
    e ▸ (show f ∈ V ⊓ U from ⟨v,u⟩))
  have hS : Stable (V ⊓ U) := fun a g hg => ⟨sv a g hg.1,su a g hg.2⟩
  exact ((iv.2 _ inf_le_left hS).resolve_left h₀).symm.trans ((iu.2 _ inf_le_right hS).resolve_left h₀)

variable (W : (G → ℂ) →ₗ[ℂ] (G → ℂ))

def Transforms (W : (G → ℂ) →ₗ[ℂ] (G → ℂ)) :=
  ∀ (u g : G) (f : G → ℂ), W (right u f) g = W f (g*u)

structure RowTest (W : (G → ℂ) →ₗ[ℂ] (G → ℂ))
    (f₁ f₂ : G → ℂ) (old new : Set G) where
  tests : Finset G
  active : tests.Nonempty
  phase : G → G → ℂ
  translates : ∀ t ∈ tests, ∀ g, g = 1 ∨ g ∈ new →
    ∀ f, f = f₁ ∨ f = f₂ → W (right t f) g = phase g t * W f g
  unitary : ∀ t ∈ tests, star (phase 1 t) * phase 1 t = 1
  split : ∀ g ∈ new, (∑ t ∈ tests, star (phase 1 t) * phase g t) = 0 ∨
    ∃ x ∈ old, ∃ c : ℂ, ∀ f, f = f₁ ∨ f = f₂ → W f g = c * W f x

namespace RowTest
variable {W} {a b : G → ℂ} {P Q : Set G} (D : RowTest W a b P Q)
def average (D : RowTest W a b P Q) (f : G → ℂ) :=
  (D.tests.card : ℂ)⁻¹ • ∑ t ∈ D.tests, star (D.phase 1 t) • right t f

theorem average_mem {V : Submodule ℂ (G → ℂ)} (hv : Stable V)
    {f : G → ℂ} (hf : f ∈ V) : D.average f ∈ V :=
  V.smul_mem _ (V.sum_mem fun i _ => V.smul_mem _ (hv i f hf))

theorem average_eval (f : G → ℂ) (hf : f = a ∨ f = b)
    (g : G) (hg : g = 1 ∨ g ∈ Q) :
    W (D.average f) g = (D.tests.card : ℂ)⁻¹ *
      (∑ t ∈ D.tests, star (D.phase 1 t) * D.phase g t) * W f g := by
  simp only [average,map_smul,map_sum,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
  rw [mul_assoc,Finset.sum_mul]
  apply congrArg
  apply Finset.sum_congr rfl
  intro t ht
  rw [D.translates _ ht g hg f hf,mul_assoc]

theorem preserved (f : G → ℂ) (hf : f = a ∨ f = b) : W (D.average f) 1 = W f 1 := by
  rw [D.average_eval f hf 1 (.inl rfl), Finset.sum_congr rfl D.unitary,Finset.sum_const,
    nsmul_eq_mul,mul_one,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr D.active)),one_mul]

theorem extends_eq (h : ∀ x ∈ P, W a x = W b x) (g) (hg : g ∈ Q) :
    W (D.average a) g = W (D.average b) g := by
  rw [D.average_eval a (.inl rfl) g (.inr hg), D.average_eval b (.inr rfl) g (.inr hg)]
  rcases D.split g hg with hz | ⟨x,hx,c,he⟩
  · rw [hz,mul_zero,zero_mul,zero_mul]
  rw [he a (.inl rfl),he b (.inr rfl),h x hx]

end RowTest

variable {W}
theorem coincidence {V U : Submodule ℂ (G → ℂ)}
    (sv : Stable V) (su : Stable U) (iv : Simple V) (iu : Simple U)
    (P : ℕ → Set G) (m : ℕ)
    (extend : ∀ i < m, ∀ f ∈ V, ∀ g ∈ U, Nonempty (RowTest W f g (P i) (P (i+1))))
    (detect : ∀ f ∈ V, ∀ g ∈ U, (∀ x ∈ P m, W f x = W g x) → f = g)
    (a b : G → ℂ) (ha : a ∈ V) (hb : b ∈ U)
    (ha' : W a 1 ≠ 0) (hb' : W b 1 ≠ 0)
    (prop : ∀ x ∈ P 0, W b 1 * W a x = W a 1 * W b x) :
    V = U := by
  have step (i) (hi : i ≤ m) : ∃ f ∈ V, ∃ g ∈ U, W f 1 ≠ 0 ∧ ∀ x ∈ P i, W f x = W g x := by
    induction i with
    | zero =>
      refine ⟨_,V.smul_mem (W b 1) ha,_,U.smul_mem (W a 1) hb,?_,fun x hx => ?_⟩
      · rw [map_smul,Pi.smul_apply,smul_eq_mul]
        exact mul_ne_zero hb' ha'
      simp only [map_smul,Pi.smul_apply,smul_eq_mul,prop x hx]
    | succ i ih =>
      obtain ⟨f,hf,g,hg,h0,he⟩ := ih (by omega)
      obtain ⟨D⟩ := extend i hi f hf g hg
      exact ⟨_,D.average_mem sv hf,_,D.average_mem su hg,
        (D.preserved f (.inl rfl)).trans_ne h0,D.extends_eq he⟩
  obtain ⟨f,hf,g,hg,h0,he⟩ := step m le_rfl
  have h := detect f hf g hg he
  subst g
  exact intersect sv su iv iu hf hg fun e => h0 (by rw [e,map_zero];rfl)

end
end GlobalGL
