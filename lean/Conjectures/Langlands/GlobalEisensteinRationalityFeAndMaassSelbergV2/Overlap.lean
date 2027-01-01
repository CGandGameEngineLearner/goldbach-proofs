import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Means

namespace ConstantTerm
open GlobalEis Unfold GlobalSeries AdelicHN Matrix
open scoped Classical Matrix
noncomputable section
variable {A F : Type} [CommRing A] [Field F] {m r : ℕ}

abbrev overlap (A : Type) [CommRing A] (m r : ℕ) :=
  radical A (m+m) m ⊓ radical A (m+m) r

def common (m r : ℕ) (i j : Fin (m+m)) := i.val < m ∧ m ≤ j.val ∧ i.val < r ∧ r ≤ j.val

def Shared (r : ℕ) (X : Mat (m+m) A) := ∀ i j, ¬ common m r i j → X i j = 0

lemma Shared.block {X : Mat (m+m) A} (h : Shared r X) :
    Block m X := fun i j hn => h i j (fun ht => hn ⟨ht.1,ht.2.1⟩)

lemma Shared.other {X : Mat (m+m) A} (h : Shared r X) :
    Block r X := fun i j hn => h i j (fun ht => hn ht.2.2)

lemma Shared.neg {X : Mat (m+m) A} (h : Shared r X) :
    Shared r (-X) := fun i j hn => by rw [Matrix.neg_apply,h i j hn,neg_zero]

lemma Shared.plus {X Y : Mat (m+m) A} (h : Shared r X) (k : Shared r Y) :
    Shared r (X+Y) := fun i j hn => by rw [Matrix.add_apply,h i j hn,k i j hn,add_zero]

lemma Shared.mem {X : Mat (m+m) A} (h : Shared r X) :
    trans h.block ∈ overlap A m r := by
  unfold overlap
  rw [radical_eq,radical_eq]
  exact ⟨⟨_,h.block,rfl⟩,⟨_,h.other,Units.ext rfl⟩⟩

lemma shared_of {X : Mat (m+m) A} (a : Block m X) (b : Block r X) : Shared r X := by
  intro i j h
  by_cases t : i.val < m ∧ m ≤ j.val
  · exact b i j (fun k => h ⟨t.1,t.2,k⟩)
  exact a _ _ t

lemma common_form {u : Big m A} (hu : u ∈ overlap A m r) :
    ∃ X : Mat (m+m) A, ∃ hx : Shared r X, u = trans hx.block := by
  obtain ⟨X,hx,he⟩ := (le_of_eq radical_eq : radical A (m+m) m ≤ transGroup A (m+m) m) hu.1
  obtain ⟨Y,hy,hf⟩ := (le_of_eq radical_eq : radical A (m+m) r ≤ transGroup A (m+m) r) hu.2
  have e : X = Y := add_left_cancel (show 1 + X = 1 + Y from congrArg Units.val (he.symm.trans hf))
  subst Y
  exact ⟨_,shared_of hx hy,he⟩

/- Apply the finite scalar coding argument from Position to the intersection. -/
lemma common_diff {O : Subring A} {φ : F →+* A} {d : Aˣ}
    {K : Subgroup (Big m A)} {g : Big m A} (hd : absorbs O K g d)
    {X : Mat (m+m) A} (hx : Shared r X)
    (he : ∀ i j, ∃ a : F, ∃ z ∈ O, X i j = φ a + d.val * z) :
    ∃ a b : overlap A m r, a.val ∈ rationals φ (m+m) ∧
      b.val ∈ K.map (MulAut.conj g).toMonoidHom ∧ trans hx.block = a.val * b.val := by
  have hh (i j : Fin (m+m)) : ∃ a : F, ∃ z ∈ O,
      (¬ common m r i j → a = 0 ∧ z = 0) ∧ X i j = φ a + d.val * z := by
    by_cases h : common m r i j
    · obtain ⟨a,z,hz,e⟩ := he i j
      exact ⟨a,z,hz,fun hn => (hn h).elim,e⟩
    exact ⟨0,0,O.zero_mem,fun _ => ⟨rfl,rfl⟩,by simp [hx i j h]⟩
  choose a z hz h0 h using hh
  let Y := Matrix.of a
  let Z := Matrix.of z
  have hy : Shared r Y := fun i j hn => (h0 i j hn).1
  have hZ : Shared r Z := fun i j hn => (h0 i j hn).2
  have hs : Shared r (Y.map φ) := fun i j hn => by simp [hy _ _ hn]
  have ht : Shared r (d.val • Z) := fun i j hn => by simp [hZ _ _ hn]
  have hta : GeneralLinearGroup.map φ (trans hy.block) = trans hs.block := by
    apply Units.ext
    change (1+Y).map φ = 1 + Y.map φ
    ext i j
    simp [Matrix.one_apply,apply_ite φ]
  refine ⟨⟨_,hs.mem⟩,⟨_,ht.mem⟩,⟨_,hta⟩,?_,?_⟩
  · have e := hd _ Z hZ.block hz 1 (Subgroup.one_mem _)
    rw [mul_one] at e
    refine ⟨_,e,?_⟩
    change g * (g⁻¹ * trans ht.block * g) * g⁻¹ = trans ht.block
    group
  · change trans hx.block = trans hs.block * trans ht.block
    rw [trans_add]
    apply Units.ext
    change 1 + X = 1 + (Y.map φ + d.val • Z)
    exact congrArg (1 + ·) (Matrix.ext fun i j => h i j)

set_option maxHeartbeats 650000 in
theorem finite_overlap {O : Subring A} {φ : F →+* A} {t : Aˣ}
    (hc : finiteCoding O) (ha : additiveApprox O φ t)
    (hd : denominatorProperty O) (hu : unitProperty O)
    (K : Subgroup (Big m A)) (hK : (K.subgroupOf (compactGroup O (m+m))).FiniteIndex)
    (r : ℕ) (g : Big m A) :
    Finite (J (rationals φ (m+m)) K (overlap A m r) g) := by
  classical
  obtain ⟨d,hd⟩ := absorbs_level O hd hu K hK g
  obtain ⟨T,hT,c,he⟩ := GlobalSeries.colour_mod hc ha d
  let N := overlap A m r
  let B := Unfold.level (rationals φ (m+m)) K N g
  let Q := N ⧸ B
  choose X hx ex using fun x : Q => common_form x.out.property
  apply Finite.of_injective (fun x : Q => fun i j => c (X x i j))
  intro x y hxy
  have hb := (hx x).neg.plus (hx y)
  have e : (x.out⁻¹ * y.out).val = trans hb.block := by
    rw [Subgroup.coe_mul,Subgroup.coe_inv,ex,ex]
    rw [show (trans (hx x).block)⁻¹ = trans (hx x).neg.block from Units.ext rfl,trans_add]
  obtain ⟨a,b,ha,hb',eq⟩ := common_diff (φ := φ) hd hb (fun i j => by
    rw [Matrix.add_apply,Matrix.neg_apply,neg_add_eq_sub]
    exact he _ _ (congrFun (congrFun hxy i) j).symm)
  have h1 : a ∈ B := (le_sup_left : (rationals φ (m+m)).comap N.subtype ≤ B) ha
  have h2 : b ∈ B :=
    (le_sup_right : (K.map (MulAut.conj g).toMonoidHom).comap N.subtype ≤ B) hb'
  have h : x.out⁻¹ * y.out ∈ B := by
    rw [show x.out⁻¹ * y.out = a*b from Subtype.ext (e.trans eq)]
    exact B.mul_mem h1 h2
  exact (QuotientGroup.out_eq' x).symm.trans
    ((QuotientGroup.eq.mpr h).trans (QuotientGroup.out_eq' y))

end
end ConstantTerm
