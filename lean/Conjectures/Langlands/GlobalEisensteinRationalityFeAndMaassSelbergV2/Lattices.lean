import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Geometry
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Int.LeastGreatest

/-!
# Reduction of adelic lattices over a function field

Choose a rational basis minimizing the sum of the powers needed to make
the columns integral, and sort these powers. If a vector maps into the
integral lattice, simultaneous approximation in the first j coordinates
would allow us to decrease the j-th power unless the j-th coefficient
has bounded denominator. Descending induction bounds the whole inverse
matrix. Reduction modulo a fixed denominator now leaves finitely many
possibilities up to an integral change of basis.

A gap between successive powers contracts the corresponding unipotent
radical. The finite-index argument uses the normal core and commutators,
so it does not require the given subgroup to be open.
-/

/-! ## Contracting the unipotent radical at arbitrary finite index -/

namespace AdelicHN
open Matrix
open scoped Matrix
noncomputable section
variable {R : Type} [CommRing R] {n : ℕ} {r : ℕ}

abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

def Block (r : ℕ) (X : Mat n R) : Prop :=
  ∀ i j, ¬(i.val < r ∧ r ≤ j.val) → X i j = 0

lemma Block.mul_zero {X Y : Mat n R} (hx : Block r X) (hy : Block r Y) : X * Y = 0 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : k.val < r
  · rw [hx i k (fun t => (not_le_of_gt h) t.2),zero_mul]
  · simp [hy k j (fun t => h t.1)]

lemma Block.neg {X : Mat n R} (hx : Block r X) : Block r (-X) := by
  intro i j h
  simp [hx i j h]

lemma Block.add {X Y : Mat n R} (hx : Block r X) (hy : Block r Y) : Block r (X + Y) := by
  intro i j h
  simp [hx i j h,hy i j h]

lemma Block.scale {X : Mat n R} (hx : Block r X) (z : R) : Block r (z • X) := by
  intro i j h
  simp [hx i j h]

def trans {X : Mat n R} (hx : Block r X) : GL (Fin n) R :=
  ⟨1+X, 1+ -X, by rw [add_mul,one_mul,mul_add,mul_one,hx.mul_zero hx.neg,add_zero, add_assoc,neg_add_cancel,add_zero],
    by rw [add_mul,one_mul,mul_add,mul_one,hx.neg.mul_zero hx,add_zero, add_assoc,add_neg_cancel,add_zero]⟩

lemma trans_add {X Y : Mat n R} (hx : Block r X) (hy : Block r Y) :
    trans hx * trans hy = trans (hx.add hy) := by
  apply Units.ext
  change (1 + X) * (1 + Y) = 1 + (X + Y)
  rw [add_mul,one_mul,mul_add,mul_one,hx.mul_zero hy,add_zero,add_assoc,add_comm Y X]

def transGroup (R : Type) [CommRing R] (n r : ℕ) : Subgroup (GL (Fin n) R) where
  carrier := {g | ∃ X : Mat n R, ∃ h : Block r X, g = trans h}
  one_mem' := ⟨0,fun _ _ _ => rfl,Units.ext (show (1 : Mat n R) = 1 + 0 by rw [add_zero])⟩
  mul_mem' := by
    rintro _ _ ⟨X,hx,rfl⟩ ⟨Y,hy,rfl⟩
    exact ⟨_,_,trans_add hx hy⟩
  inv_mem' := by
    rintro _ ⟨X,hx,rfl⟩
    exact ⟨_,hx.neg,Units.ext rfl⟩

lemma radical_eq : radical R n r = transGroup R n r := by
  apply le_antisymm
  · unfold radical
    rw [Subgroup.closure_le]
    intro g hg
    have h : Block r (g.val - 1) := by
      intro i j hn
      by_cases hij : i = j
      · subst j
        rw [Matrix.sub_apply,hg.1,one_apply_eq,sub_self]
      · rw [Matrix.sub_apply,hg.2 _ _ hij hn,one_apply_ne hij,sub_zero]
    exact ⟨_,h,Units.ext (show g.val = 1 + (g.val - 1) by rw [add_comm,sub_add_cancel])⟩
  · rintro _ ⟨X,hx,rfl⟩
    apply Subgroup.subset_closure
    refine ⟨fun i => ?_,fun i j hij hn => ?_⟩
    · change (1+X) i i = 1
      rw [Matrix.add_apply,hx _ _ (by omega),one_apply_eq,add_zero]
    · change (1+X) i j = 0
      rw [Matrix.add_apply,hx _ _ hn,one_apply_ne hij,add_zero]

def torus (u : Fin n → Rˣ) : GL (Fin n) R :=
  ⟨Matrix.diagonal (fun i => (u i).val),Matrix.diagonal (fun i => (u i).inv),
    by rw [diagonal_mul_diagonal]; simp [diagonal_one],
    by rw [diagonal_mul_diagonal]; simp [diagonal_one]⟩

lemma torus_mul (u w : Fin n → Rˣ) : torus u * torus w = torus (u*w) := by
  apply Units.ext
  exact Matrix.diagonal_mul_diagonal _ _

lemma torus_pow (u : Fin n → Rˣ) (m : ℕ) : torus u ^ m = torus (u^m) := by
  induction m with
  | zero =>
    rw [pow_zero,pow_zero]
    exact Units.ext Matrix.diagonal_one.symm
  | succ m ih => rw [pow_succ,ih,torus_mul,pow_succ]

lemma trans_torus {X Y : Mat n R} (hx : Block r X) (hy : Block r Y) (u : Fin n → Rˣ)
    (h : ∀ i j, X i j * (u j).val = (u i).val * Y i j) :
    trans hx * torus u = torus u * trans hy := by
  apply Units.ext
  let D := Matrix.diagonal (fun i => (u i).val)
  change (1+X) * D = D * (1+Y)
  rw [add_mul,mul_add,one_mul,mul_one]
  congr 1
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  exact h i j

def stretch (r : ℕ) (u : Rˣ) : Fin n → Rˣ := fun i => if i.val < r then u else 1

lemma stretch_trans {X : Mat n R} (hx : Block r X) (u : Rˣ) (m : ℕ) :
    torus (stretch (n := n) r u) ^ m * trans hx =
      trans (hx.scale (u.val ^ m)) * (torus (stretch r u) ^ m) := by
  rw [torus_pow]
  symm
  apply trans_torus
  intro i j
  by_cases h : i.val < r ∧ r ≤ j.val
  · simp [stretch,h.1,not_lt.mpr h.2]
  · simp [hx _ _ h]


lemma trans_scaled {X : Mat n R} (hx : Block r X) (s : R) :
    trans (hx.scale (s-1)) = trans (hx.scale s) * (trans hx)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq,trans_add]
  apply Units.ext
  change 1 + ((s-1) • X + X) = 1 + s • X
  rw [sub_smul,one_smul,sub_add_cancel]

section
variable {G : Type} [Group G] (K0 K : Subgroup G)

lemma commutator_level {b x y z k : G} (hk : k ∈ K0)
    (hx : b⁻¹*x*b ∈ K0) (hy : b⁻¹*y*b ∈ K0)
    (hz : z = x ^ (K.subgroupOf K0).normalCore.index * y *
      (x ^ (K.subgroupOf K0).normalCore.index)⁻¹ * y⁻¹) :
    (b*k)⁻¹ * z * (b*k) ∈ K := by
  let U := (K.subgroupOf K0).normalCore
  let X : K0 := ⟨b⁻¹*x*b,hx⟩
  let Y : K0 := ⟨b⁻¹*y*b,hy⟩
  let B : K0 := ⟨k,hk⟩
  have h1 := U.pow_index_mem X
  have h2 := U.mul_mem h1 (Subgroup.Normal.conj_mem _ (U.inv_mem h1) Y)
  have h3 := (K.subgroupOf K0).normalCore_le (Subgroup.Normal.conj_mem
    _ h2 B⁻¹)
  change k⁻¹ * ((b⁻¹*x*b) ^ U.index * (b⁻¹*y*b * ((b⁻¹*x*b) ^ U.index)⁻¹ * (b⁻¹*y*b)⁻¹)) *
    k⁻¹⁻¹ ∈ K at h3
  have he (m : ℕ) : (b⁻¹*x*b)^m = b⁻¹*x^m*b := by
    induction m with
    | zero => group
    | succ m ih => rw [pow_succ,ih,pow_succ]; group
  rw [he] at h3
  rw [hz]
  convert h3 using 1
  unfold U
  group
end
end
end AdelicHN
namespace AdelicHN
open Matrix
open scoped Matrix
noncomputable section
variable {R : Type} [CommRing R] {n r : ℕ} (O : Subring R)

def compactGroup (n : ℕ) := (GeneralLinearGroup.map (n := Fin n) O.subtype).range
def clean (X : Mat n R) := ∀ i j, X i j ∈ O

theorem mem_compact (g : GL (Fin n) R) :
    g ∈ compactGroup O n ↔ clean O g.val ∧ clean O g.inv := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨fun i j => (x.val i j).property,fun i j => (x.inv i j).property⟩
  · rintro ⟨hv,hi⟩
    let X : Mat n O := Matrix.of fun i j => ⟨g.val i j,hv i j⟩
    let Y : Mat n O := Matrix.of fun i j => ⟨g.inv i j,hi i j⟩
    let f : Mat n O →+* Mat n R := RingHom.mapMatrix O.subtype
    have inj : Function.Injective f := fun A B he => by
      ext i j
      exact congrArg (fun M : Mat n R => M i j) he
    have h1 : X * Y = 1 := inj (by rw [map_mul,map_one];exact g.val_inv)
    have h2 : Y * X = 1 := inj (by rw [map_mul,map_one];exact g.inv_val)
    exact ⟨⟨X,Y,h1,h2⟩,Units.ext rfl⟩

lemma clean_mul {X Y : Mat n R} (hx : clean O X) (hy : clean O Y) : clean O (X*Y) := by
  intro i j
  rw [Matrix.mul_apply]
  exact O.sum_mem fun k _ => O.mul_mem (hx _ k) (hy k _)

lemma clean_one : clean O (1 : Mat n R) := by
  intro i j
  rw [Matrix.one_apply]
  split <;> simp

lemma clean_of_small {d : R} (b : GL (Fin n) R) (h1 : clean O (d • b.val))
    (h2 : clean O (d • b.inv)) (X : Mat n R)
    (hx : ∀ i j, ∃ y ∈ O, X i j = (d*d)*y) :
    clean O (b.inv * (1 + X) * b.val) := by
  choose y hy he using hx
  let Y : Mat n R := Matrix.of y
  have h : X = (d*d) • Y := by ext i j; exact he i j
  rw [mul_add, Matrix.mul_one,add_mul,b.inv_val]
  have hh : b.inv * X * b.val = (d • b.inv) * Y * (d • b.val) := by
    simp only [h,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [hh]
  exact fun i j => O.add_mem (clean_one O i j) (clean_mul O (clean_mul O (Y := Y) h2 hy) h1 i j)

lemma conjugate_level {d : R} (b : GL (Fin n) R) (h1 : clean O (d • b.val))
    (h2 : clean O (d • b.inv)) (g : GL (Fin n) R)
    (hv : ∀ i j, ∃ y ∈ O, (g.val - 1) i j = (d*d)*y)
    (hi : ∀ i j, ∃ y ∈ O, (g.inv - 1) i j = (d*d)*y) :
    b⁻¹*g*b ∈ compactGroup O n := by
  have v := clean_of_small O b h1 h2 _ hv
  have a := clean_of_small O b h1 h2 _ hi
  rw [add_comm,sub_add_cancel] at v a
  apply (mem_compact _ _).mpr
  refine ⟨v,?_⟩
  change clean O (b.inv * (g.inv * b.val))
  rw [← Matrix.mul_assoc]
  exact a

lemma stretch_level {d : R} (b : GL (Fin n) R) (h1 : clean O (d • b.val))
    (h2 : clean O (d • b.inv)) (u : Rˣ) (hi : u.inv ∈ O) (hu : ∃ y ∈ O, u.val - 1 = d*d*y)
    (r : ℕ) : b⁻¹ * torus (stretch r u) * b ∈ compactGroup O n := by
  have hh (v : Rˣ) (hv : ∃ y ∈ O, v.val - 1 = d*d*y) (i j : Fin n) :
      ∃ y ∈ O, ((torus (stretch r v)).val - 1) i j = d*d*y := by
    change ∃ y ∈ O, (Matrix.diagonal (fun i : Fin n => (stretch r v i).val) - 1) i j = _
    by_cases he : i = j
    · subst j
      by_cases hf : i.val < r
      · simpa [stretch,hf] using hv
      · exact ⟨0,O.zero_mem,by simp [stretch,hf]⟩
    · exact ⟨0,O.zero_mem,by simp [he]⟩
  refine conjugate_level O b h1 h2 _ (hh u hu) ?_
  have he : (torus (stretch (n := n) r u)).inv = (torus (stretch r u⁻¹)).val := by
    apply congrArg Matrix.diagonal
    funext i
    simp only [stretch]
    split <;> rfl
  rw [he]
  apply hh
  obtain ⟨y,hy,ey⟩ := hu
  refine ⟨-(u.inv*y),O.neg_mem (O.mul_mem hi hy),?_⟩
  change u.inv - 1 = _
  calc
    _ = -(u.inv * (u.val - 1)) := by rw [mul_sub,u.inv_val,mul_one,neg_sub]
    _ = _ := by rw [ey]; ring

lemma trans_level {d : R} (b : GL (Fin n) R) (h1 : clean O (d • b.val))
    (h2 : clean O (d • b.inv)) {X : Mat n R} (hx : Block r X) (hy : clean O X) :
    b⁻¹ * trans (hx.scale (d*d)) * b ∈ compactGroup O n := by
  apply conjugate_level O b h1 h2
  · change ∀ i j, ∃ y ∈ O, (1 + (d*d) • X - 1) i j = _
    rw [add_sub_cancel_left]
    exact fun i j => ⟨_,hy i j,rfl⟩
  · change ∀ i j, ∃ y ∈ O, (1 + -((d*d) • X) - 1) i j = _
    rw [add_sub_cancel_left]
    exact fun i j => ⟨_,O.neg_mem (hy i j),by simp⟩

end
end AdelicHN
namespace AdelicHN
open Matrix
open scoped Matrix
noncomputable section
variable {R : Type} [CommRing R] {n r : ℕ} (O : Subring R)

def denominatorProperty : Prop := ∀ (n : ℕ) (b : GL (Fin n) R),
  ∃ d : Rˣ, clean O (d.val • b.val) ∧ clean O (d.val • b.inv)

def unitProperty : Prop := ∀ (d : Rˣ) (m : ℕ), 0 < m →
  ∃ u : Rˣ, u.inv ∈ O ∧ (∃ y ∈ O, u.val - 1 = d.val*d.val*y) ∧ IsUnit (u.val^m - 1)

def absorbs (K : Subgroup (GL (Fin n) R)) (b : GL (Fin n) R) (c : Rˣ) :=
  ∀ (r : ℕ) (X : Mat n R) (hx : Block r X), clean O X →
  ∀ k ∈ compactGroup O n, (b*k)⁻¹ * trans (hx.scale c.val) * (b*k) ∈ K

theorem absorbs_level (hd : denominatorProperty O) (hu : unitProperty O)
    (K : Subgroup (GL (Fin n) R)) (hK : (K.subgroupOf (compactGroup O n)).FiniteIndex)
    (b : GL (Fin n) R) : ∃ c, absorbs O K b c := by
  let U := (K.subgroupOf (compactGroup O n)).normalCore
  let m := U.index
  have hm : 0 < m := Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := U))
  obtain ⟨d,h₁,h₂⟩ := hd n b
  obtain ⟨u,hi,h,⟨v,hv⟩⟩ := hu d m hm
  refine ⟨v * (d*d),fun r X hx hy k hk => ?_⟩
  refine commutator_level (compactGroup O n) K hk (stretch_level O b h₁ h₂ u hi h r)
    (trans_level O b h₁ h₂ hx hy) ?_
  rw [stretch_trans,mul_inv_cancel_right,← trans_scaled]
  apply Units.ext
  change 1 + ((v.val * (d.val*d.val)) • X) = 1 +
    ((u.val^m - 1) • ((d.val*d.val) • X))
  rw [smul_smul,hv]

def scaleDiag (t : Rˣ) (m : Fin n → ℤ) := torus (fun i => t ^ m i)

def additiveApprox {F : Type} [Field F] (f : F →+* R) (t : Rˣ) :=
  ∀ c : Rˣ, ∃ B : ℤ, 0 ≤ B ∧ ∀ l : ℤ, B < l → ∀ x : R,
    ∃ a : F, ∃ y ∈ O, (x - f a) * (t ^ l : Rˣ).val = c.val * y

variable {F : Type} [Field F] (f : F →+* R)

lemma moved_block (X : Mat n R) (hx : Block r X)
    {t c : Rˣ} (m : Fin n → ℤ)
    (he : ∀ i j : Fin n, i.val < r → r ≤ j.val → ∀ x : R,
      ∃ a : F, ∃ y ∈ O, (x - f a) * (t ^ (m j - m i) : Rˣ).val = c.val * y) :
    ∃ A : Mat n F, ∃ hA : Block r A, ∃ Y : Mat n R, ∃ hY : Block r Y, clean O Y ∧
      trans hx * scaleDiag t m = GeneralLinearGroup.map f (trans hA) * scaleDiag t m *
        trans (hY.scale c.val) := by
  have h (i j : Fin n) : ∃ a : F, ∃ y ∈ O, (¬ (i.val < r ∧ r ≤ j.val) → a = 0 ∧ y = 0) ∧
      (X i j - f a) * (t ^ (m j - m i) : Rˣ).val = c.val * y := by
    by_cases hij : i.val < r ∧ r ≤ j.val
    · obtain ⟨a,y,hy,h⟩ := he i j hij.1 hij.2 (X i j)
      exact ⟨a,y,hy,fun hn => (hn hij).elim,h⟩
    · exact ⟨0,0,O.zero_mem,fun _ => ⟨rfl,rfl⟩,by simp [hx i j hij]⟩
  choose a y hy h0 hxy using h
  let A : Mat n F := Matrix.of a
  let Y : Mat n R := Matrix.of y
  have hA : Block r A := fun i j hn => (h0 i j hn).1
  have hY : Block r Y := fun i j hn => (h0 i j hn).2
  refine ⟨A,hA,Y,hY,hy,?_⟩
  have ha : Block r (A.map f) := fun i j hn => by simp [hA _ _ hn]
  have hg : GeneralLinearGroup.map f (trans hA) = trans ha := by
    apply Units.ext
    change (1+A).map f = 1 + A.map f
    ext i j
    simp [Matrix.one_apply,apply_ite f]
  let Z := X + -(A.map f)
  have hz : Block r Z := hx.add ha.neg
  have heq : trans hx = trans ha * trans hz := by
    rw [trans_add]
    apply Units.ext
    change 1 + X = 1 + (A.map f + (X + -(A.map f)))
    rw [add_comm X,← add_assoc (A.map f),add_neg_cancel,zero_add]
  rw [heq,hg,mul_assoc, mul_assoc]
  congr 1
  apply trans_torus
  intro i j
  have hl := hxy i j
  have hm : t^(m j) = t^(m i) * t^(m j - m i) := by rw [← zpow_add,add_comm,sub_add_cancel]
  change (X i j + -f (a i j)) * (t ^ m j : Rˣ).val = (t ^ m i : Rˣ).val * (c.val * y i j)
  rw [← sub_eq_add_neg,hm,Units.val_mul,mul_left_comm,hl]

lemma contract_one (hd : denominatorProperty O) (hu : unitProperty O)
    {t : Rˣ} (ha : additiveApprox O f t)
    (K : Subgroup (GL (Fin n) R)) (hK : (K.subgroupOf (compactGroup O n)).FiniteIndex)
    (b : GL (Fin n) R) :
    ∃ B : ℤ, 0 ≤ B ∧ ∀ (m : Fin n → ℤ) r, gapAt m r B → ∀ k ∈ compactGroup O n,
      contracted (GeneralLinearGroup.map f).range K (radical R n r) (scaleDiag t m * b * k) := by
  obtain ⟨c,hc⟩ := absorbs_level O hd hu K hK b
  obtain ⟨B,hB,happrox⟩ := ha c
  refine ⟨B,hB,fun m r hr k hk w => ?_⟩
  have hw : w.val ∈ transGroup R n r := (le_of_eq radical_eq) w.property
  obtain ⟨X,hx,hw⟩ := hw
  obtain ⟨A,hA,Y,hY,hy,he⟩ := moved_block O f X hx (t := t) (c := c) m
    (fun i j hi hj => happrox _ (hr.2.2 i j hi hj))
  let a := GeneralLinearGroup.map f (trans hA)
  let y := trans (hY.scale c.val)
  have harr : a ∈ radical R n r := by
    rw [radical_eq]
    have h : Block r (A.map f) := fun i j hn => by simp [hA _ _ hn]
    refine ⟨_,h,Units.ext ?_⟩
    change (1+A).map f = 1 + A.map f
    ext i j
    simp [Matrix.one_apply,apply_ite f]
  refine ⟨⟨a,harr⟩,⟨trans hA,rfl⟩,(b*k)⁻¹*y*(b*k),hc r Y hY hy k hk,?_⟩
  change w.val * (scaleDiag t m * b * k) =
    a * (scaleDiag t m * b * k) * ((b*k)⁻¹*y*(b*k))
  rw [hw,← mul_assoc,← mul_assoc,he]
  change a * scaleDiag t m * y * b * k = _
  group

lemma contract_finite (hd : denominatorProperty O) (hu : unitProperty O)
    {t : Rˣ} (ha : additiveApprox O f t)
    (K : Subgroup (GL (Fin n) R)) (hK : (K.subgroupOf (compactGroup O n)).FiniteIndex)
    (S : Finset (GL (Fin n) R)) :
    ∃ B : ℤ, 0 ≤ B ∧ ∀ (m : Fin n → ℤ) r, gapAt m r B → ∀ b ∈ S, ∀ k ∈ compactGroup O n,
      contracted (GeneralLinearGroup.map f).range K (radical R n r) (scaleDiag t m * b * k) := by
  classical
  choose B hB hh using contract_one O f hd hu ha K hK
  let T := insert 0 (S.image B)
  let u := T.max' (Finset.insert_nonempty 0 _)
  refine ⟨u,Finset.le_max' _ _ (Finset.mem_insert_self _ _),fun m r h b hb => ?_⟩
  have h' : B b ≤ u := Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b,hb,rfl⟩))
  exact hh b m r ⟨h.1,h.2.1,fun i j hi hj => lt_of_le_of_lt h' (h.2.2 i j hi hj)⟩

end
end AdelicHN

/-! ## Denominators and units in the integral adeles -/

namespace AdelicHN
open Matrix Module IsDedekindDomain WithZero
open scoped Matrix WithZero
noncomputable section
variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]

def integers (R S F : Type) [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F] :
    Subring (Adele R S F) :=
  {/- integral -/carrier := {a | (∀ v : HeightOneSpectrum R, a.1 v ∈ v.adicCompletionIntegers F) ∧ (∀ v : HeightOneSpectrum S, a.2 v ∈ v.adicCompletionIntegers F)}
  /- products -/ mul_mem' := fun ha hb => ⟨fun v => Subring.mul_mem _ (ha.1 v) (hb.1 v),fun v => Subring.mul_mem _ (ha.2 v) (hb.2 v)⟩
  /- identity -/ one_mem' := ⟨fun _ => Subring.one_mem _,fun _ => Subring.one_mem _⟩
  /- addition -/ add_mem' := fun ha hb => ⟨fun v => Subring.add_mem _ (ha.1 v) (hb.1 v),fun v => Subring.add_mem _ (ha.2 v) (hb.2 v)⟩
  /- zero     -/ zero_mem' := ⟨fun _ => Subring.zero_mem _,fun _ => Subring.zero_mem _⟩
  /- negation -/ neg_mem' := fun ha => ⟨fun v => Subring.neg_mem _ (ha.1 v),fun v => Subring.neg_mem _ (ha.2 v)⟩ }

open Filter
lemma unit_criterion (a : Adele R S F) :
    IsUnit a ↔ (∀ p, a.1 p ≠ 0) ∧ (∀ p, a.2 p ≠ 0) ∧
      (∀ᶠ p in cofinite, Valued.v (a.1 p) = 1) := by
  constructor
  · rintro ⟨u,rfl⟩
    have h (p : HeightOneSpectrum R) : u.val.1 p * u.inv.1 p = 1 :=
      congrArg (fun a : Adele R S F => a.1 p) u.val_inv
    have h' (p : HeightOneSpectrum S) : u.val.2 p * u.inv.2 p = 1 :=
      congrArg (fun a : Adele R S F => a.2 p) u.val_inv
    refine ⟨fun p => left_ne_zero_of_mul_eq_one (h p),fun p => left_ne_zero_of_mul_eq_one (h' p),?_⟩
    filter_upwards [u.val.1.cofinite_mem_adicCompletionIntegers,
      u.inv.1.cofinite_mem_adicCompletionIntegers] with p hv hi
    exact le_antisymm hv (calc
      1 = Valued.v (u.val.1 p * u.inv.1 p) := by rw [h,map_one]
      _ ≤ _ := by rw [map_mul]; exact mul_le_of_le_one_right zero_le hi)
  · rintro ⟨ha,hb,hc⟩
    let x : FiniteAdeleRing R F := ⟨fun p => (a.1 p)⁻¹, by
      filter_upwards [hc] with p hp
      change Valued.v (a.1 p)⁻¹ ≤ 1
      rw [map_inv₀,hp,inv_one]⟩
    let y : Adele R S F := (x,fun p => (a.2 p)⁻¹)
    have he : a*y = 1 := Prod.ext (FiniteAdeleRing.ext F (fun p => mul_inv_cancel₀ (ha p)))
      (funext fun p => mul_inv_cancel₀ (hb p))
    exact ⟨⟨a,y,he,(mul_comm _ _).trans he⟩,rfl⟩

lemma make_unit (x : ∀ p : HeightOneSpectrum R, p.adicCompletion F)
    (y : ∀ p : HeightOneSpectrum S, p.adicCompletion F)
    (hx : ∀ p, x p ≠ 0) (hy : ∀ p, y p ≠ 0)
    (hc : ∀ᶠ p in cofinite, Valued.v (x p) = 1) :
    ∃ u : (Adele R S F)ˣ, (∀ p, u.val.1 p = x p) ∧ ∀ p, u.val.2 p = y p := by
  let a : Adele R S F := (⟨x,hc.mono fun p h => h.le⟩,y)
  obtain ⟨u,hu⟩ := (unit_criterion a).mpr ⟨hx,hy,hc⟩
  exact ⟨u,fun p => congrArg (fun z => z.1 p) hu,fun p => congrArg (fun z => z.2 p) hu⟩

lemma local_denominator {K : Type} [Field K] (v : Valuation K ℤᵐ⁰)
    {n : ℕ} (b : GL (Fin n) K) :
    ∃ d : K, d ≠ 0 ∧ (∀ i j, v (d*b.val i j) ≤ 1) ∧ (∀ i j, v (d*b.inv i j) ≤ 1) ∧
      ((∀ i j, v (b.val i j) ≤ 1) → (∀ i j, v (b.inv i j) ≤ 1) → v d = 1) := by
  obtain ⟨x,hx,h₁,e₁⟩ := entryBound b v
  obtain ⟨y,hy,h₂,e₂⟩ := entryBound b⁻¹ v
  have hp : 0 < v (x*y) := by rw [map_mul]; exact mul_pos (zero_lt_one.trans_le hx) (zero_lt_one.trans_le hy)
  refine ⟨(x*y)⁻¹,inv_ne_zero (v.ne_zero_iff.mp hp.ne'),fun i j => ?_,fun i j => ?_,fun h h' => ?_⟩
  · rw [map_mul,map_inv₀,inv_mul_le_iff₀ hp,mul_one,map_mul]
    exact (h₁ i j).trans (le_mul_of_one_le_right zero_le hy)
  · rw [map_mul,map_inv₀,inv_mul_le_iff₀ hp,mul_one,map_mul]
    exact (h₂ i j).trans (le_mul_of_one_le_left zero_le hx)
  · rw [map_inv₀,map_mul,e₁ h,e₂ h',one_mul,inv_one]

theorem ad_denominators : denominatorProperty (integers R S F) := by
  intro n b
  choose x hx hx₁ hx₂ hx₃ using fun p : HeightOneSpectrum R =>
    local_denominator Valued.v (GeneralLinearGroup.map (placeFin p) b)
  choose y hy hy₁ hy₂ _ using fun p : HeightOneSpectrum S =>
    local_denominator Valued.v (GeneralLinearGroup.map (placeInf p) b)
  have he : ∀ᶠ p in cofinite, Valued.v (x p) = 1 := by
    filter_upwards [cofiniteMatrix (b.val.map Prod.fst),cofiniteMatrix (b.inv.map Prod.fst)] with p hv hi
    exact hx₃ p hv hi
  obtain ⟨u,hu,hu'⟩ := make_unit x y hx hy he
  refine ⟨u,fun i j => ⟨fun p => ?_, fun p => ?_⟩,fun i j => ⟨fun p => ?_,fun p => ?_⟩⟩
  · change Valued.v (u.val.1 p * (b.val i j).1 p) ≤ 1
    rw [hu]; exact hx₁ p i j
  · change Valued.v (u.val.2 p * (b.val i j).2 p) ≤ 1
    rw [hu']; exact hy₁ p i j
  · change Valued.v (u.val.1 p * (b.inv i j).1 p) ≤ 1
    rw [hu]; exact hx₂ p i j
  · change Valued.v (u.val.2 p * (b.inv i j).2 p) ≤ 1
    rw [hu']; exact hy₂ p i j

lemma localUnit {K : Type} [Field K] (v : Valuation K ℤᵐ⁰)
    (hv : Function.Surjective v) {m : ℕ} (hm : 0 < m) (d : K) (hd : d ≠ 0) :
    ∃ x : K, v x = 1 ∧ x^m - 1 ≠ 0 ∧ v (x-1) ≤ v (d*d) ∧
      ((∃ z : K, v z = 1 ∧ v (z^m - 1) = 1) → v d = 1 → v (x^m - 1) = 1) := by
  classical
  by_cases h : (∃ z : K, v z = 1 ∧ v (z^m - 1) = 1) ∧ v d = 1
  · obtain ⟨⟨x,hx,hx'⟩,h⟩ := h
    refine ⟨x,hx,v.ne_zero_iff.mp (by rw [hx'];exact one_ne_zero),?_,fun _ _ => hx'⟩
    apply le_trans (v.map_sub _ _)
    rw [hx,map_mul,h,map_one,one_mul,max_self]
  let bound := min 0 (v (d*d)).log
  choose z hz using fun l : ℕ => hv (exp (bound - (l : ℤ) - 1))
  have inj : Function.Injective (fun l => 1 + z l) := by
    intro a b hab
    have he := congrArg v (add_left_cancel hab)
    rw [hz,hz,exp_inj] at he
    omega
  have he : ∃ l, (1 + z l)^m - 1 ≠ 0 := by
    by_contra! h'
    let s := Polynomial.nthRootsFinset m (1 : K)
    have hs : ∀ l, 1 + z l ∈ s := fun l =>
      (Polynomial.mem_nthRootsFinset hm _).mpr (sub_eq_zero.mp (h' l))
    exact (Set.infinite_range_of_injective inj) (s.finite_toSet.subset (Set.range_subset_iff.mpr hs))
  obtain ⟨l,hl⟩ := he
  refine ⟨_,v.map_one_add_of_lt ?_,hl,?_,fun hh h' => False.elim (h ⟨hh,h'⟩)⟩
  · rw [hz,exp_lt_one_iff]; unfold bound; omega
  · rw [add_sub_cancel_left,hz,← le_log_iff_exp_le (v.ne_zero_iff.mpr (mul_ne_zero hd hd))]
    unfold bound
    omega

lemma cofinite_scalar {x : F} (hx : x ≠ 0) :
    ∀ᶠ p : HeightOneSpectrum R in cofinite, Valued.v (algebraMap F (p.adicCompletion F) x) = 1 := by
  let u := Units.mk0 x hx
  exact ((unit_criterion (S := R) (diag R R x)).mp (u.isUnit.map (diag R R))).2.2

lemma cofinite_choice [Infinite F] {m : ℕ} (hm : 0 < m) :
    ∀ᶠ p : HeightOneSpectrum R in cofinite,
      ∃ x : p.adicCompletion F, Valued.v x = 1 ∧ Valued.v (x^m-1) = 1 := by
  classical
  let s := insert 0 (Polynomial.nthRootsFinset m (1 : F))
  obtain ⟨x,hx⟩ := s.exists_notMem
  have hn : x ≠ 0 := fun h => hx (Finset.mem_insert.mpr (Or.inl h))
  have hp : x^m - 1 ≠ 0 := fun h => hx (Finset.mem_insert_of_mem
    ((Polynomial.mem_nthRootsFinset hm _).mpr (sub_eq_zero.mp h)))
  filter_upwards [cofinite_scalar (R := R) hn,cofinite_scalar (R := R) hp] with p hv hu
  refine ⟨_,hv,?_⟩
  rwa [map_sub,map_pow,map_one] at hu

lemma ad_unit_test (a : Adele R S F) :
    IsUnit a ↔ (∀ p, placeFin p a ≠ 0) ∧ (∀ p, placeInf p a ≠ 0) ∧
      (∀ᶠ p in cofinite, Valued.v (placeFin p a) = 1) := unit_criterion a

lemma mem_integers (a : Adele R S F) :
    a ∈ integers R S F ↔ (∀ p, Valued.v (placeFin p a) ≤ 1) ∧
      (∀ p, Valued.v (placeInf p a) ≤ 1) := Iff.rfl

lemma local_div {K : Type} [Field K] (v : Valuation K ℤᵐ⁰)
    (f : Adele R S F →+* K) (d : (Adele R S F)ˣ) (x : Adele R S F)
    (h : v (f x) ≤ v (f d.val * f d.val)) :
    v (f ((d*d).inv * x)) ≤ 1 := by
  rw [map_mul,map_mul]
  apply le_trans (mul_le_mul_of_nonneg_left h zero_le)
  rw [← map_mul, ← map_mul, ← map_mul]
  change v (f ((d*d).inv * (d*d).val)) ≤ 1
  rw [Units.inv_val,map_one,map_one]

set_option maxHeartbeats 500000 in
theorem ad_units [Infinite F] : unitProperty (integers R S F) := by
  intro d m hm
  obtain ⟨hdf,hdi,hda⟩ := (unit_criterion d.val).mp d.isUnit
  choose x hx hx' hx'' hx₀ using fun p : HeightOneSpectrum R =>
    localUnit Valued.v (HeightOneSpectrum.valuedAdicCompletion_surjective F p) hm _ (hdf p)
  choose y hy hy' hy'' _ using fun p : HeightOneSpectrum S =>
    localUnit Valued.v (HeightOneSpectrum.valuedAdicCompletion_surjective F p) hm _ (hdi p)
  obtain ⟨u,hu,hw⟩ := make_unit x y
    (fun p => Valued.v.ne_zero_iff.mp (by rw [hx];exact one_ne_zero))
    (fun p => Valued.v.ne_zero_iff.mp (by rw [hy];exact one_ne_zero)) (Eventually.of_forall hx)
  change ∀ p, placeFin p u.val = x p at hu
  change ∀ p, placeInf p u.val = y p at hw
  refine ⟨u,?_,⟨(d*d).inv * (u.val-1),?_,?_⟩,?_⟩
  · rw [mem_integers]
    constructor
    · intro p
      have h := congrArg (fun a => Valued.v (placeFin p a)) u.val_inv
      rw [map_mul,map_mul,hu,hx,one_mul,map_one,map_one] at h
      exact h.le
    · intro p
      have h := congrArg (fun a => Valued.v (placeInf p a)) u.val_inv
      rw [map_mul,map_mul,hw,hy,one_mul,map_one,map_one] at h
      exact h.le
  · rw [mem_integers]
    constructor
    · intro p
      apply local_div
      rw [map_sub,hu,map_one]
      exact hx'' p
    · intro p
      apply local_div
      rw [map_sub,hw,map_one]
      exact hy'' p
  · change u.val - 1 = (d*d).val * ((d*d).inv * (u.val - 1))
    rw [← mul_assoc,Units.val_inv,one_mul]
  · rw [ad_unit_test]
    refine ⟨fun p => ?_,fun p => ?_,?_⟩
    · rw [map_sub,map_pow,hu,map_one]
      exact hx' p
    · rw [map_sub,map_pow,hw,map_one]
      exact hy' p
    · filter_upwards [cofinite_choice (R := R) (F := F) hm,hda] with p ha hb
      rw [map_sub,map_pow,hu,map_one]
      exact hx₀ p ha hb

def uniformScale (t : (Adele R S F)ˣ) : Prop :=
  (∀ p, placeFin p t.val = 1) ∧ (∀ p, Valued.v (placeInf p t.val) = exp (-1))

theorem uniformScale_exists : ∃ t : (Adele R S F)ˣ, uniformScale t := by
  choose y hy using fun p : HeightOneSpectrum S =>
    HeightOneSpectrum.valuedAdicCompletion_surjective F p (exp (-1))
  obtain ⟨t,ht,ht'⟩ := make_unit (fun p : HeightOneSpectrum R => (1 : p.adicCompletion F)) y
    (fun _ => one_ne_zero)
    (fun p => Valued.v.ne_zero_iff.mp (by rw [hy];exact exp_ne_zero))
    (Eventually.of_forall fun _ => map_one _)
  exact ⟨t,ht,fun p => (congrArg Valued.v (ht' p)).trans (hy p)⟩

lemma uniformScale.pow {t : (Adele R S F)ˣ} (h : uniformScale t) (m : ℤ) (hm : 0 ≤ m) :
    (∀ p, placeFin p (t^m : (Adele R S F)ˣ).val = 1) ∧
    (∀ p, Valued.v (placeInf p (t^m : (Adele R S F)ˣ).val) = exp (-m)) := by
  lift m to ℕ using hm
  rw [zpow_natCast,Units.val_pow_eq_pow_val]
  refine ⟨fun p => ?_,fun p => ?_⟩
  · rw [map_pow,h.1,one_pow]
  · rw [map_pow,map_pow,h.2,← exp_nsmul]
    simp

theorem scale_mod_center (t : (Adele R S F)ˣ)
    {n : ℕ} [NeZero n] (m : Fin n → ℤ) :
    scaleDiag t m =
      torus (fun _ : Fin n => t ^ (m 0)) * scaleDiag t (fun i => m i - m 0) := by
  unfold scaleDiag
  rw [torus_mul]
  apply congrArg torus
  funext i
  rw [Pi.mul_apply,← zpow_add,add_comm,sub_add_cancel]

end
end AdelicHN

/-! ## Approximation at finite places and polynomial parts at infinity -/

namespace AdelicHN
open Matrix IsDedekindDomain HeightOneSpectrum
open scoped Matrix WithZero
noncomputable section

/- Adapt the finite approximation argument from
   Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.FiniteApproximation
   to arbitrary Dedekind domains and their fraction fields. -/
variable (R K : Type) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

theorem cutPoles (x : K) (a : HeightOneSpectrum R → R) :
    ∃ b : R, ∀ w : HeightOneSpectrum R,
      w.valuation K ((algebraMap R K (b - a w)) * x) ≤ 1 := by
  classical
  let S := HeightOneSpectrum.Support R x
  let _ : Finite S := (HeightOneSpectrum.Support.finite R x).to_subtype
  let n : S → ℕ := fun w => (w.val.valuation K x).log.toNat
  let I : S → Ideal R := fun w => w.val.asIdeal ^ n w
  have hc : Pairwise (Function.onFun IsCoprime I) :=
    fun i j h => (i.val.isCoprime_of_ne j.val (fun e => h (Subtype.ext e))).pow
  obtain ⟨q,hq⟩ := Ideal.quotientInfToPiQuotient_surj hc
    (fun w => Ideal.Quotient.mk (I w) (a w.val))
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨b,fun w => ?_⟩
  rw [map_mul]
  by_cases h : 1 < w.valuation K x
  · let i : S := ⟨w,h⟩
    have e := congrFun hq i
    rw [Ideal.quotientInfToPiQuotient_mk',Ideal.Quotient.eq] at e
    have hb := (w.intValuation_le_pow_iff_mem (b - a w) (n i)).mpr e
    have hx := WithZero.exp_log ((zero_le.trans_lt h).ne')
    rw [w.valuation_of_algebraMap]
    apply le_trans (mul_le_mul_of_nonneg_right hb zero_le)
    rw [← hx, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
    change -((w.valuation K x).log.toNat : ℤ) + (w.valuation K x).log ≤ 0
    omega
  · apply le_trans (mul_le_mul_of_nonneg_right (w.valuation_le_one _) zero_le)
    rw [one_mul]
    exact le_of_not_gt h

theorem onePlace (v : HeightOneSpectrum R) (x : v.adicCompletion K) :
    ∃ b : K, Valued.v (x - algebraMap K (v.adicCompletion K) b) ≤ 1 ∧
      ∀ w : HeightOneSpectrum R, w ≠ v → w.valuation K b ≤ 1 := by
  classical
  have ho : IsOpen {y : v.adicCompletion K | Valued.v (x-y) ≤ 1} :=
    (Valued.isOpen_valuationSubring (v.adicCompletion K)).preimage (continuous_const.sub continuous_id)
  obtain ⟨a,ha⟩ := (v.denseRange_algebraMap K).exists_mem_open ho ⟨x,by simp⟩
  change Valued.v (x - algebraMap K (v.adicCompletion K) a) ≤ 1 at ha
  obtain ⟨b,hb⟩ := cutPoles R K a (fun w => if w = v then 1 else 0)
  let t := algebraMap R K b * a
  refine ⟨t,?_,?_⟩
  · let f := algebraMap K (v.adicCompletion K)
    have h : v.valuation K (t - a) ≤ 1 := by
      simpa [t,sub_mul] using hb v
    have he : Valued.v (f a - f t) ≤ 1 := by
      rw [Valuation.map_sub_swap, ← map_sub]
      exact (v.valuedAdicCompletion_eq_valuation' _).trans_le h
    rw [← sub_add_sub_cancel x (f a)]
    exact Valued.v.map_add_le ha he
  · intro w hw
    simpa [t,hw] using hb w

theorem finiteApproximation (x : FiniteAdeleRing R K) :
    ∃ a : K, ∀ v : HeightOneSpectrum R,
      Valued.v (x v - algebraMap K (v.adicCompletion K) a) ≤ 1 := by
  classical
  let s := (IsDedekindDomain.FiniteAdeleRing.finite_valued_one_lt x).toFinset
  choose b hb good using fun v => onePlace R K v (x v)
  refine ⟨∑ v ∈ s, b v,fun w => ?_⟩
  let f := algebraMap K (w.adicCompletion K)
  have h (v) (hv : w ≠ v) : Valued.v (f (b v)) ≤ 1 :=
    (w.valuedAdicCompletion_eq_valuation' _).trans_le (good v w hv)
  by_cases hw : w ∈ s
  · rw [← Finset.add_sum_erase s b hw,map_add,map_sum,← sub_sub]
    exact Valued.v.map_sub_le (hb w) (Valued.v.map_sum_le fun i hi =>
      h i (Finset.mem_erase.mp hi).1.symm)
  · rw [map_sum]
    apply Valued.v.map_sub_le
    · exact le_of_not_gt (fun he => hw (by rw [show s = _ from rfl,Set.Finite.mem_toFinset]; exact he))
    · exact Valued.v.map_sum_le fun i hi => h i (fun e => hw (e.symm ▸ hi))



lemma clear_poles (x : FiniteAdeleRing R K) :
    ∃ a : R, a ≠ 0 ∧ ∀ p, Valued.v (algebraMap K (p.adicCompletion K) (algebraMap R K a) * x p) ≤ 1 := by
  classical
  let s := x.finite_valued_one_lt.toFinset
  choose b hb he using fun p : HeightOneSpectrum R =>
    adicCompletion.mul_nonZeroDivisor_mem_adicCompletionIntegers p (x p)
  have h (p : HeightOneSpectrum R) (t : Finset (HeightOneSpectrum R)) :
      Valued.v (algebraMap K (p.adicCompletion K) (algebraMap R K (∏ q ∈ t, b q))) ≤ 1 :=
    p.coe_algebraMap_mem R K _
  refine ⟨∏ p ∈ s, b p,Finset.prod_ne_zero_iff.mpr (fun p _ => nonZeroDivisors.ne_zero (hb p)),fun p => ?_⟩
  by_cases hp : p ∈ s
  · rw [← Finset.mul_prod_erase s b hp,map_mul (algebraMap R K),map_mul (algebraMap K (p.adicCompletion K)),mul_comm _ (x p),← mul_assoc,map_mul]
    exact (mul_le_of_le_one_right zero_le (h p _)).trans (he p)
  · have h' : Valued.v (x p) ≤ 1 := le_of_not_gt fun hh => hp (Set.Finite.mem_toFinset _ |>.mpr hh)
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le h').trans (h p _)


end
end AdelicHN

namespace AdelicHN
open IsDedekindDomain WithZero
open scoped Polynomial WithZero
noncomputable section
variable (k F : Type) [Field k] [Field F] [Algebra k[X] F] [Algebra (RatFunc k) F]
    [IsScalarTower k[X] (RatFunc k) F] [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
    [DecidableEq (RatFunc k)] (S : Subring F) [IsDedekindDomain S] [IsFractionRing S F]
    (hS : ∀ x : F, x ∈ S ↔ IsIntegral (RatFunc.inftyValuation k).valuationSubring x)

omit [Algebra.IsSeparable (RatFunc k) F] in
include hS in
theorem polynomial_part :
    ∃ N : ℤ, 0 ≤ N ∧ ∀ z : F, ∃ a : FunctionField.ringOfIntegers k F,
      ∀ p : HeightOneSpectrum S, p.valuation F (z-a.val) ≤ exp N := by
  classical
  obtain ⟨s,b,hb⟩ := FiniteDimensional.exists_is_basis_integral k[X] (RatFunc k) F
  have := infFinite S hS
  let _ := Fintype.ofFinite (HeightOneSpectrum S)
  let t := insert (0 : ℤ) (Finset.univ.image (fun i : s × HeightOneSpectrum S =>
    (i.2.valuation F (b i.1)).log))
  let N := t.max' (Finset.insert_nonempty 0 _)
  have hN : 0 ≤ N := Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
  have hbound (i : s) (p : HeightOneSpectrum S) : p.valuation F (b i) ≤ exp N :=
    le_exp_of_log_le (Finset.le_max' t (p.valuation F (b i)).log (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(i,p),Finset.mem_univ _,rfl⟩)))
  refine ⟨N,hN,fun z => ?_⟩
  let c := fun i : s => b.repr z i
  let P := fun i => (c i).num /ₘ (c i).denom
  let Q := fun i => algebraMap k[X] (RatFunc k) (P i)
  let T := fun i => algebraMap (RatFunc k) F (Q i) * b i
  have ht (i : s) : IsIntegral k[X] (T i) := by
    unfold T Q
    rw [← IsScalarTower.algebraMap_apply k[X] (RatFunc k) F]
    exact isIntegral_algebraMap.mul (hb i)
  let a := ∑ i, T i
  have ha : IsIntegral k[X] a := IsIntegral.sum _ (fun i _ => ht i)
  refine ⟨⟨a,ha⟩,fun p => ?_⟩
  have he : z - a = ∑ i, algebraMap (RatFunc k) F (c i - Q i) * b i := by
    simp only [map_sub,sub_mul,Finset.sum_sub_distrib]
    have e : ∑ i, algebraMap (RatFunc k) F (c i) * b i = z := by
      simpa only [c,Algebra.smul_def] using b.sum_repr z
    rw [e]
  change p.valuation F (z-a) ≤ _
  rw [he]
  apply Valuation.map_sum_le
  intro i _
  let y : VR k := ⟨c i - Q i,(part_small k (c i)).le⟩
  have hr : algebraMap (RatFunc k) F (c i - Q i) ∈ S :=
    (hS _).mpr (isIntegral_algebraMap (R := VR k) (A := F) (x := y))
  let r : S := ⟨_,hr⟩
  rw [map_mul]
  exact le_trans (mul_le_of_le_one_left zero_le (p.valuation_le_one r)) (hbound i p)

end
end AdelicHN

/-! ## Approximating adeles with a uniform error bound -/

namespace AdelicHN
open IsDedekindDomain WithZero
open scoped Matrix WithZero Polynomial
noncomputable section
variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]

def partProperty (R S F : Type) [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F] : Prop :=
  ∃ N : ℤ, 0 ≤ N ∧ ∀ z : F, ∃ a : R,
    ∀ p : HeightOneSpectrum S, p.valuation F (z - algebraMap R F a) ≤ exp N

theorem basicApprox [Finite (HeightOneSpectrum S)] (hp : partProperty R S F) :
    ∃ N : ℤ, 0 ≤ N ∧ ∀ x : Adele R S F, ∃ a : F,
      (∀ p, Valued.v (placeFin p (x - diag R S a)) ≤ 1) ∧
      (∀ p, Valued.v (placeInf p (x - diag R S a)) ≤ exp N) := by
  classical
  obtain ⟨N,hN,h⟩ := hp
  refine ⟨N,hN,fun x => ?_⟩
  obtain ⟨a,ha⟩ := finiteApproximation R F x.1
  let y : FiniteAdeleRing S F :=
    ⟨fun p => placeInf p (x - diag R S a), Filter.eventually_cofinite.mpr (Set.toFinite _)⟩
  obtain ⟨b,hb⟩ := finiteApproximation S F y
  obtain ⟨c,hc⟩ := h b
  refine ⟨a + algebraMap R F c,?_,?_⟩
  · intro p
    rw [map_add,← sub_sub,map_sub]
    exact Valued.v.map_sub_le (ha p) (p.coe_algebraMap_mem R F c)
  · intro p
    let f := algebraMap F (p.adicCompletion F)
    rw [map_add,← sub_sub,map_sub]
    change Valued.v (y p - f (algebraMap R F c)) ≤ exp N
    rw [← sub_add_sub_cancel (y p) (f b)]
    apply Valued.v.map_add_le ((hb p).trans (one_le_exp_iff.mpr hN))
    rw [← map_sub]
    exact (p.valuedAdicCompletion_eq_valuation' _).trans_le (hc p)

theorem scale_approx [Finite (HeightOneSpectrum S)] (hp : partProperty R S F)
    {t : (Adele R S F)ˣ} (ht : uniformScale t) :
    additiveApprox (integers R S F) (diag R S) t := by
  classical
  intro c
  obtain ⟨a,ha,haf⟩ := clear_poles R F c.inv.1
  let u := Units.map (diag R S).toMonoidHom (Units.mk0 (algebraMap R F a)
    ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr ha))
  have eu : u.val = diag R S (algebraMap R F a) := rfl
  obtain ⟨N,hN,h⟩ := basicApprox hp
  let w := u.val * c.inv
  have wf (p : HeightOneSpectrum R) : Valued.v (placeFin p w) ≤ 1 := haf p
  let _ := Fintype.ofFinite (HeightOneSpectrum S)
  let s := insert (0 : ℤ) (Finset.univ.image (fun p : HeightOneSpectrum S =>
    (Valued.v (placeInf p w)).log))
  let M := s.max' (Finset.insert_nonempty 0 _)
  have hM : 0 ≤ M := Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
  have wi (p : HeightOneSpectrum S) : Valued.v (placeInf p w) ≤ exp M :=
    le_exp_of_log_le (Finset.le_max' s (Valued.v (placeInf p w)).log
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩)))
  refine ⟨N+M,by omega,fun l hl x => ?_⟩
  obtain ⟨v,hv,hi⟩ := h (u.inv * x)
  let y := u.inv * x - diag R S v
  let z := (t ^ l : (Adele R S F)ˣ).val
  obtain ⟨ez,ez'⟩ := ht.pow l (by omega)
  refine ⟨algebraMap R F a * v,w * y * z,?_,?_⟩
  · rw [mem_integers]
    constructor
    · intro p
      have e : placeFin p z = 1 := ez p
      rw [map_mul,e,mul_one,map_mul,map_mul]
      exact (mul_le_of_le_one_right zero_le (hv p)).trans (wf p)
    · intro p
      have e : Valued.v (placeInf p z) = exp (-l) := ez' p
      rw [map_mul,map_mul,e,map_mul,map_mul]
      have h' : exp M * exp N * exp (-l) ≤ (1 : ℤᵐ⁰) := by
        rw [← exp_add, ← exp_add,exp_le_one_iff]
        omega
      exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (wi p) (hi p) zero_le zero_le) zero_le) h'
  · rw [map_mul,← eu]
    change (x-u.val * diag R S v) * z = c.val * (u.val * c.inv * (u.inv * x - diag R S v) * z)
    have e : c.val * (u.val * c.inv) = u.val := by rw [mul_left_comm,c.val_inv,mul_one]
    rw [← mul_assoc, ← mul_assoc,e,mul_sub,← mul_assoc,u.val_inv,one_mul]

end
end AdelicHN

/-! ## Reduction by rational bases and diagonal rescaling -/

namespace AdelicHN
open IsDedekindDomain Matrix
open scoped Matrix
noncomputable section
variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]

def frameProperty (n : ℕ) (t : (Adele R S F)ˣ)
    (D : GL (Fin n) (Adele R S F) → Space F n → ℤ) : Prop :=
  ∃ (S₀ : Finset (GL (Fin n) (Adele R S F))) (a C : ℤ), 0 < a ∧
    frameBound (GeneralLinearGroup.map (diag R S)).range (compactGroup (integers R S F) n)
      (scaleDiag t) D S₀ a C

theorem reduction_of_frame [Infinite F] [Finite (HeightOneSpectrum S)] {n : ℕ} [NeZero n]
    (h : partProperty R S F) {t : (Adele R S F)ˣ} (ht : uniformScale t)
    (D : GL (Fin n) (Adele R S F) → Space F n → ℤ)
    (hD : frameProperty n t D) (z : (Adele R S F)ˣ →* GL (Fin n) (Adele R S F))
    (hz : ∀ w, z w = torus (fun _ => w)) :
    reductionData (GeneralLinearGroup.map (diag R S)).range (compactGroup (integers R S F) n) z D := by
  obtain ⟨S₀,a,C,ha,hc⟩ := hD
  refine ⟨scaleDiag t,S₀,a,C,ha,hc,fun m => ⟨_,⟨_,hz _⟩,scale_mod_center t m⟩,?_⟩
  intro K _ hk
  exact contract_finite _ (diag R S) ad_denominators ad_units (scale_approx h ht) K hk S₀
end
end AdelicHN

/-! ## The line generated by each rational column -/

namespace AdelicHN
open IsDedekindDomain Matrix Module WithZero
open scoped Matrix WithZero
noncomputable section

lemma val_zpow {A K : Type} [CommRing A] [Field K] (v : Valuation K ℤᵐ⁰) (f : A →+* K)
    (u : Aˣ) (e : ℤ) (h : v (f u.val) = exp e) (m : ℤ) :
    v (f (u^m : Aˣ).val) = exp (m * e) := by
  have he : f (u^m : Aˣ).val = (f u.val)^m := by
    change (Units.map f.toMonoidHom (u ^ m)).val = _
    rw [map_zpow]
    exact Units.val_zpow_eq_zpow_val _ _
  rw [he,map_zpow₀,h,← exp_zsmul,zsmul_eq_mul,Int.cast_id]

variable {F K : Type} [Field F] [Field K] {n : ℕ} {W : Space F n}

lemma lineCost (b : Basis (Fin 1) F W) (f : F →+* K) (g : GL (Fin n) K)
    (v : Valuation K ℤᵐ⁰) (x : K) {m : ℤ} (hx : v x = exp (-m))
    (h : ∀ i, chart b f g i 0 * x ∈ v.valuationSubring) :
    cost b f g v ≤ m := by
  obtain ⟨B,hB,e⟩ := cost_spec b f g v
  let y := fun _ : Fin 1 => x
  have hy : ∀ i, (chart b f g *ᵥ y) i ∈ v.valuationSubring := by
    intro i
    simpa only [Matrix.mulVec,dotProduct,Fin.sum_univ_one,y] using h i
  have hi := ((localFrame_iff _ _ _ _ _).mp hB (B.inv *ᵥ y)).mp (by
    rw [mulVec_mulVec y B.val,B.val_inv,one_mulVec]
    exact hy) 0
  rw [v.mem_valuationSubring_iff] at hi
  have hbi := det_invlog v B e
  rw [det_fin_one] at hbi
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_one,y] at hi
  rw [map_mul,hx,hbi,← exp_add,exp_le_one_iff] at hi
  omega

lemma lineBasis {x : Fin n → F} (hx : x ≠ 0) :
    ∃ W : Space F n, ⊥ < W ∧ finrank F W = 1 ∧
      ∃ b : Basis (Fin 1) F W, (b 0).val = x := by
  let W := Submodule.span F {x}
  have h : finrank F W = 1 := finrank_span_singleton hx
  let y : W := ⟨x,Submodule.subset_span (Set.mem_singleton _)⟩
  have hy : y ≠ 0 := fun e => hx (congrArg Subtype.val e)
  exact ⟨W,bot_lt_iff_ne_bot.mpr (mt Submodule.span_singleton_eq_bot.mp hx),h,
    FiniteDimensional.basisSingleton _ h y hy,
    congrArg Subtype.val (FiniteDimensional.basisSingleton_apply _ h y hy _)⟩

lemma nonzero_col (γ : GL (Fin n) F) (i : Fin n) : (fun j => γ.val j i) ≠ 0 := by
  intro h
  have he := congrArg (fun x : Mat n F => x i i) γ.inv_val
  change (γ.inv * γ.val) i i = (1 : Mat n F) i i at he
  rw [Matrix.mul_apply,Matrix.one_apply_eq,Finset.sum_eq_zero (fun j _ => by
    have hx : γ.val j i = 0 := congrFun h j
    rw [hx,mul_zero])] at he
  exact zero_ne_one he

variable {R S : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
variable (q : HeightOneSpectrum R → ℕ) (t : HeightOneSpectrum S → ℕ)

lemma degree_of_basis [Finite (HeightOneSpectrum S)] (hp : ProductFormula q t F)
    (g : GL (Fin n) (Adele R S F)) {d : ℕ} (b : Basis (Fin d) F W) :
    degree q t g W = amount q t b g := by
  have hd : d = finrank F W := by simpa using (finrank_eq_card_basis b).symm
  subst d
  exact amount_independent q t hp _ _ _

def integralFrame (g : GL (Fin n) (Adele R S F)) (γ : GL (Fin n) F)
    (u : (Adele R S F)ˣ) (m : Fin n → ℤ) :=
  clean (integers R S F) (g.inv * γ.val.map (diag R S) * (scaleDiag u m).val)

lemma column_expression (g : GL (Fin n) (Adele R S F)) (γ : GL (Fin n) F)
    (u : (Adele R S F)ˣ) (m : Fin n → ℤ)
    (f : Adele R S F →+* K) (i : Fin n) (b : Basis (Fin 1) F W)
    (hb : (b 0).val = fun j => γ.val j i) (j : Fin n) :
    f ((g.inv * γ.val.map (diag R S) * (scaleDiag u m).val) j i) =
      chart b (f.comp (diag R S)) (GeneralLinearGroup.map f g) j 0 * f (u ^ m i : (Adele R S F)ˣ).val := by
  change f ((g.inv * γ.val.map (diag R S) * Matrix.diagonal (fun k => (u^m k : (Adele R S F)ˣ).val)) j i) = _
  rw [Matrix.mul_diagonal,map_mul]
  congr 1
  simp only [chart,cols,Matrix.mul_apply,map_sum,map_mul,hb,Matrix.map_apply,Matrix.of_apply,RingHom.comp_apply]
  rfl

def delta (t : HeightOneSpectrum S → ℕ) := ∑' p, (t p : ℤ)

set_option maxHeartbeats 500000 in
theorem frame_line [Finite (HeightOneSpectrum S)] (hp : ProductFormula q t F)
    {g : GL (Fin n) (Adele R S F)} {γ : GL (Fin n) F} {u : (Adele R S F)ˣ}
    {m : Fin n → ℤ} (hu : uniformScale u) (h : integralFrame g γ u m) (i : Fin n) :
    lineBound (degree q t) g (-(delta t * m i)) := by
  obtain ⟨W,hW,hr,b,hb⟩ := lineBasis (nonzero_col γ i)
  refine ⟨W,hW,hr,?_⟩
  rw [degree_of_basis q t hp g b]
  have h1 (p : HeightOneSpectrum R) : atFin b g p ≤ 0 := by
    let f := placeFin (F := F) (S := S) p
    have he := val_zpow Valued.v f u 0 (by rw [show f u.val = 1 from hu.1 p,map_one,exp_zero]) (m i)
    rw [mul_zero,← neg_zero] at he
    apply lineCost b (f.comp (diag R S)) (GeneralLinearGroup.map f g) Valued.v _ he
    intro j
    rw [← column_expression g γ u m f i b hb]
    exact (h j i).1 p
  have h2 (p : HeightOneSpectrum S) : atInf b g p ≤ m i := by
    let f := placeInf (F := F) (R := R) p
    have he := val_zpow Valued.v f u (-1) (hu.2 p) (m i)
    rw [mul_neg_one] at he
    apply lineCost b (f.comp (diag R S)) (GeneralLinearGroup.map f g) Valued.v _ he
    intro j
    rw [← column_expression g γ u m f i b hb]
    exact (h j i).2 p
  have hf : (∑' p, (q p : ℤ) * atFin b g p) ≤ 0 :=
    tsum_nonpos (fun p => mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (h1 p))
  have hi : (∑' p, (t p : ℤ) * atInf b g p) ≤ delta t * m i := by
    let _ := Fintype.ofFinite (HeightOneSpectrum S)
    unfold delta
    rw [tsum_fintype, tsum_fintype, Finset.sum_mul]
    exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h2 p) (Int.natCast_nonneg _)
  unfold amount
  omega

end
end AdelicHN

/-! ## Finite quotients of integral adeles by fixed denominators -/

namespace AdelicHN
open IsDedekindDomain HeightOneSpectrum
open scoped Matrix WithZero
noncomputable section

def finiteResidues (R : Type) [CommRing R] : Prop :=
  ∀ a : R, a ≠ 0 → Finite (R ⧸ Ideal.span ({a} : Set R))

variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]

def whole (x : FiniteAdeleRing R F) := ∀ p, Valued.v (x p) ≤ 1

lemma encodeSingle (hf : finiteResidues R) (w : FiniteAdeleRing R F) :
    ∃ (T : Type) (_ : Finite T) (c : FiniteAdeleRing R F → T),
      ∀ x y, whole x → whole y → c x = c y → whole (w * (x - y)) := by
  classical
  obtain ⟨r,hr,hw⟩ := clear_poles R F w
  let f := algebraMap R F
  let g := fun p : HeightOneSpectrum R => algebraMap F (p.adicCompletion F)
  choose a ha using fun x : FiniteAdeleRing R F => finiteApproximation R F (w*x)
  have h (x : FiniteAdeleRing R F) : ∃ b : R, whole x → f b = f r * a x := by
    by_cases hx : whole x
    · suffices e : f r * a x ∈ f.range from
        let ⟨b,hb⟩ := e
        ⟨b, fun _ => hb⟩
      apply mem_integers_of_valuation_le_one F
      intro p
      rw [← p.valuedAdicCompletion_eq_valuation']
      change Valued.v (g p (f r * a x)) ≤ 1
      rw [map_mul,← sub_sub_cancel (w p * x p) (g p (a x)),mul_sub,← mul_assoc]
      refine Valued.v.map_sub_le ?_ ?_
      · rw [map_mul]
        exact (mul_le_of_le_one_right zero_le (hx p)).trans (hw p)
      · rw [map_mul]
        exact (mul_le_of_le_one_right zero_le (ha x p)).trans (p.coe_algebraMap_mem R F r)
    · exact ⟨0,fun H => False.elim (hx H)⟩
  choose b hb using h
  let I := Ideal.span ({r} : Set R)
  refine ⟨R ⧸ I,hf r hr,fun x => Ideal.Quotient.mk I (b x),fun x y hx hy he p => ?_⟩
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  have e := congrArg f hz
  rw [map_sub,map_mul,hb x hx,hb y hy,← mul_sub] at e
  have H := mul_left_cancel₀ ((map_ne_zero_iff f (IsFractionRing.injective R F)).mpr hr) e
  have hval : Valued.v ((w p * x p - g p (a x)) - (w p * y p - g p (a y))) ≤ 1 :=
    Valued.v.map_sub_le (ha x p) (ha y p)
  change Valued.v (w p * (x p - y p)) ≤ 1
  rw [sub_sub_sub_comm,← map_sub,H,← mul_sub] at hval
  have hh := Valued.v.map_add_le hval (show Valued.v (g p (f z)) ≤ 1 from p.coe_algebraMap_mem R F z)
  rwa [sub_add_cancel] at hh

def atInfinity [Finite (HeightOneSpectrum S)] (x : Adele R S F) : FiniteAdeleRing S F :=
  ⟨x.2, Filter.eventually_cofinite.mpr (Set.toFinite _)⟩

def finiteCoding {A : Type} [CommRing A] (O : Subring A) : Prop :=
  ∀ w : A, ∃ (T : Type) (_ : Finite T) (c : A → T),
    ∀ x y, x ∈ O → y ∈ O → c x = c y → w * (x-y) ∈ O

set_option maxHeartbeats 600000 in
theorem ad_coding [Finite (HeightOneSpectrum S)] (hr : finiteResidues R) (hs : finiteResidues S) :
    finiteCoding (integers R S F) := by
  intro w
  obtain ⟨T,hT,c,h⟩ := encodeSingle hr w.1
  obtain ⟨U,hU,d,h'⟩ := encodeSingle hs (atInfinity w)
  refine ⟨T × U,inferInstance,fun x => (c x.1,d (atInfinity x)),fun x y hx hy he => ?_⟩
  exact ⟨h x.1 y.1 hx.1 hy.1 (congrArg Prod.fst he),
    h' (atInfinity x) (atInfinity y) hx.2 hy.2 (congrArg Prod.snd he)⟩

end
end AdelicHN

/-! ## Simultaneous approximation for all column gaps -/

namespace AdelicHN
noncomputable section
variable {A F : Type} [CommRing A] [Field F]
  {O : Subring A} {f : F →+* A} {t : Aˣ}

def multipliers {A : Type} [CommRing A] (O : Subring A) : Prop :=
  ∃ b : ℕ → A, (∀ i, b i ∈ O) ∧ ∀ i j, i ≠ j → IsUnit (b i - b j)

lemma approximationColours (hc : finiteCoding O) (ha : additiveApprox O f t) :
    ∃ (T : Type) (_ : Finite T) (c : A → T),
      ∀ x y, c x = c y → ∃ a : F, t.inv * (x - y - f a) ∈ O := by
  obtain ⟨N,_,h⟩ := ha t
  let u := t ^ (N+1)
  choose a z hz eq using h (N+1) (by omega)
  obtain ⟨T,hT,c,he⟩ := hc u.inv
  refine ⟨T,hT,fun x => c (z x),fun x y hxy => ⟨a x - a y,?_⟩⟩
  have H (x : A) : t.inv * (x - f (a x)) = u.inv * z x := by
    apply (Units.mul_left_inj u).mp
    rw [mul_assoc,show (x - f (a x)) * u.val = t.val * z x from eq x,
      ← mul_assoc,t.inv_val,one_mul,mul_right_comm,u.inv_val,one_mul]
  rw [map_sub,← sub_sub_sub_comm,mul_sub,H,H,← mul_sub]
  exact he _ _ (hz x) (hz y) hxy

lemma shift_error (ht : t.val ∈ O) (x : A) (m : ℤ) (hm : -1 ≤ m)
    (h : ∃ a : F, t.inv * ((t^m : Aˣ).inv * x - f a) ∈ O) :
    ∃ a : F, x - f a * (t^m : Aˣ).val ∈ O := by
  obtain ⟨a,ha⟩ := h
  have hpow : (t^(m+1) : Aˣ).val ∈ O := by
    rw [← Int.toNat_of_nonneg (show 0 ≤ m+1 by omega),zpow_natCast,Units.val_pow_eq_pow_val]
    exact O.pow_mem ht _
  have H := O.mul_mem hpow ha
  rw [zpow_add,zpow_one,Units.val_mul,← mul_assoc, mul_assoc _ t.val,t.val_inv,mul_one,
    mul_sub,← mul_assoc,Units.val_inv,one_mul,mul_comm _ (f a)] at H
  exact ⟨_,H⟩

def simultaneous (O : Subring A) (f : F →+* A) (t : Aˣ) (n : ℕ) : Prop :=
  ∃ d : Aˣ, d.val ∈ O ∧ ∀ (w : Fin n → A) (m : Fin n → ℤ),
    ∃ c ∈ O, ∃ u ∈ O, d.val = u * c ∧
      ∀ i, -1 ≤ m i → ∃ a : F, c * w i - f a * (t^(m i) : Aˣ).val ∈ O

theorem simultaneous_of_coding (hc : finiteCoding O) (hb : multipliers O)
    (ha : additiveApprox O f t) (ht : t.val ∈ O) (n : ℕ) :
    simultaneous O f t n := by
  classical
  obtain ⟨T,hT,C,hC⟩ := approximationColours hc ha
  obtain ⟨b,hb,hu⟩ := hb
  let _ := Fintype.ofFinite T
  let N := Fintype.card (Fin n → T) + 1
  let p := fun ij : Fin N × Fin N => if ij.1 = ij.2 then 1 else b ij.1 - b ij.2
  have hp (ij : Fin N × Fin N) : p ij ∈ O := by
    unfold p
    split
    · exact O.one_mem
    · exact O.sub_mem (hb _) (hb _)
  have hp' (ij : Fin N × Fin N) : IsUnit (p ij) := by
    unfold p
    split
    · exact isUnit_one
    · exact hu _ _ (Fin.val_ne_of_ne (by assumption))
  obtain ⟨d,hd⟩ := (IsUnit.prod_univ_iff.mpr hp' :
    IsUnit (∏ ij : Fin N × Fin N, p ij))
  refine ⟨d,hd.symm ▸ O.prod_mem (fun ij _ => hp ij),fun w m => ?_⟩
  let col := fun j : Fin N => fun i : Fin n => C ((t^m i : Aˣ).inv * (b j * w i))
  obtain ⟨j,k,hjk,e⟩ := Fintype.exists_ne_map_eq_of_card_lt col (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  let u := ∏ ij ∈ Finset.univ.erase (j,k), p ij
  refine ⟨b j - b k,O.sub_mem (hb _) (hb _),u,O.prod_mem (fun ij _ => hp ij),?_,?_⟩
  · rw [hd,← Finset.prod_erase_mul _ p (Finset.mem_univ (j,k))]
    simp only [u,p,ite_eq_right hjk]
  intro i hi
  apply shift_error ht _ (m i) hi
  rw [sub_mul,mul_sub]
  exact hC _ _ (congrFun e i)

end
end AdelicHN

/-! ## Minimal total scaling and replacement of a column -/

namespace AdelicHN
open Matrix
open scoped Matrix
noncomputable section
variable {A F : Type} [CommRing A] [Field F] {n : ℕ}

def adjusted (g : GL (Fin n) A) (f : F →+* A) (γ : GL (Fin n) F)
    (t : Aˣ) (m : Fin n → ℤ) := g⁻¹ * GeneralLinearGroup.map f γ * scaleDiag t m

def liftColumn (f : F →+* A) (t : Aˣ) (m : Fin n → ℤ) (j : Fin n)
    (a : Fin n → F) := fun i => f (a i) * (t^(m j - 1 - m i) : Aˣ).val

def optimal (O : Subring A) (f : F →+* A) (t : Aˣ) (m : Fin n → ℤ) (H : Mat n A) :=
  ∀ (j : Fin n) (a : Fin n → F), (∀ i, (H *ᵥ liftColumn f t m j a) i ∈ O) → a j = 0

variable {O : Subring A} {f : F →+* A} {t : Aˣ} {m : Fin n → ℤ}
    {g : GL (Fin n) A} {γ : GL (Fin n) F}

lemma adjusted_entry (g : GL (Fin n) A) (f : F →+* A) (γ : GL (Fin n) F)
    (t : Aˣ) (m : Fin n → ℤ) (i j : Fin n) :
    (adjusted g f γ t m).val i j = (g.inv * γ.val.map f) i j * (t^m j : Aˣ).val :=
  Matrix.mul_diagonal _ _ _ _

lemma swapBasis (h : clean O (adjusted g f γ t m).val) (e : Equiv.Perm (Fin n)) :
    ∃ b : GL (Fin n) F, clean O (adjusted g f b t (m ∘ e)).val := by
  have hn : (γ.val.submatrix id e).det ≠ 0 := by
    rw [det_permute']
    exact mul_ne_zero ((Equiv.Perm.sign e).isUnit.map (Int.castRingHom F)).ne_zero
      (GeneralLinearGroup.det γ).ne_zero
  let b := GeneralLinearGroup.mkOfDetNeZero _ hn
  refine ⟨b,fun i j => ?_⟩
  have H := h i (e j)
  rw [adjusted_entry,Matrix.mul_apply] at H ⊢
  exact H

lemma least_frame (O : Subring A) (g : GL (Fin n) A) (f : F →+* A) (t : Aˣ)
    (h : ∃ (m : Fin n → ℤ) (γ : GL (Fin n) F), clean O (adjusted g f γ t m).val)
    (hb : ∃ z : ℤ, ∀ (m : Fin n → ℤ) (γ : GL (Fin n) F),
      clean O (adjusted g f γ t m).val → ∀ i, z ≤ m i) :
    ∃ (m : Fin n → ℤ) (γ : GL (Fin n) F), Monotone m ∧ clean O (adjusted g f γ t m).val ∧
      ∀ (l : Fin n → ℤ) (b : GL (Fin n) F), clean O (adjusted g f b t l).val →
        ∑ i, m i ≤ ∑ i, l i := by
  let P := fun z : ℤ => ∃ (m : Fin n → ℤ) (γ : GL (Fin n) F),
    clean O (adjusted g f γ t m).val ∧ ∑ i, m i = z
  obtain ⟨z,hz⟩ := hb
  have lower : ∃ l, ∀ a, P a → l ≤ a := by
    refine ⟨∑ _ : Fin n, z,?_⟩
    rintro _ ⟨m,γ,hm,rfl⟩
    exact Finset.sum_le_sum (fun i _ => hz m γ hm i)
  obtain ⟨m,γ,h⟩ := h
  obtain ⟨_,⟨m',γ',hm,rfl⟩,hl⟩ := Int.exists_least_of_bdd lower ⟨_,m,γ,h,rfl⟩
  obtain ⟨b,hb⟩ := swapBasis hm (Tuple.sort m')
  refine ⟨_,b,Tuple.monotone_sort m',hb,fun l c hc => ?_⟩
  exact (Equiv.sum_comp (Tuple.sort m') m').trans_le (hl _ ⟨l,c,hc,rfl⟩)

lemma change_column (X : Mat n A) (f : F →+* A) (t : Aˣ) (m : Fin n → ℤ)
    (j : Fin n) (a : Fin n → F) (i : Fin n) :
    ((X * ((1 : Mat n F).updateCol j a).map f) i j) * (t^(m j-1) : Aˣ).val =
      ((X * (scaleDiag t m).val) *ᵥ liftColumn f t m j a) i := by
  rw [Matrix.mul_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  change X i k * f ((1 : Mat n F).updateCol j a k j) * _ =
    (X * Matrix.diagonal (fun l => (t^m l : Aˣ).val)) i k * (f (a k) * (t^(m j-1-m k) : Aˣ).val)
  rw [updateCol_self,Matrix.mul_diagonal]
  have eq : (t^(m j-1) : Aˣ).val = (t^m k : Aˣ).val * (t^(m j-1-m k) : Aˣ).val := by
    rw [← Units.val_mul,← zpow_add,add_comm (m k),sub_add_cancel]
  rw [eq]
  ac_rfl

lemma least_optimal
    (h : clean O (adjusted g f γ t m).val)
    (hl : ∀ (l : Fin n → ℤ) (b : GL (Fin n) F), clean O (adjusted g f b t l).val →
        ∑ i, m i ≤ ∑ i, l i) : optimal O f t m (adjusted g f γ t m).val := by
  intro j a ha
  by_contra hn
  let E := (1 : Mat n F).updateCol j a
  have hE : E.det ≠ 0 := by
    change ((1 : Mat n F).updateCol j a).det ≠ 0
    rwa [← cramer_apply,cramer_one]
  let b := GeneralLinearGroup.mkOfDetNeZero E hE
  let l := fun i => m i - if i = j then 1 else 0
  have hh : clean O (adjusted g f (γ*b) t l).val := by
    intro i k
    rw [adjusted_entry]
    change (g.inv * (γ.val * E).map f) i k * _ ∈ O
    rw [Matrix.map_mul,← Matrix.mul_assoc]
    by_cases he : k = j
    · subst k
      rw [show l j = m j - 1 by simp [l],change_column]
      exact ha i
    have e : (g.inv * γ.val.map f * E.map f) i k = (g.inv * γ.val.map f) i k := by
      generalize (g.inv * γ.val.map f) = X
      simp [Matrix.mul_apply,E,he,Matrix.one_apply]
    rw [e,show l k = m k by simp [l,he],← adjusted_entry]
    exact h i k
  have H := hl l (γ*b) hh
  simp [l,Finset.sum_sub_distrib] at H

end
end AdelicHN

/-! ## Uniform denominators by descending induction on the columns -/

namespace AdelicHN
open Matrix
open scoped Matrix
noncomputable section

variable {A F : Type} [CommRing A] [Field F] {n : ℕ}
    {O : Subring A} {f : F →+* A} {t : Aˣ} {m : Fin n → ℤ} {H : Mat n A}

def clears (O : Subring A) (f : F →+* A) (t : Aˣ) (n : ℕ) (d : A) :=
  ∀ (w : Fin n → A) (e : Fin n → ℤ),
    ∃ c ∈ O, ∃ u ∈ O, d = u * c ∧
      ∀ i, -1 ≤ e i → ∃ a : F, c * w i - f a * (t^(e i) : Aˣ).val ∈ O

lemma clear_at (h : clean O H) (ho : optimal O f t m H) (hm : Monotone m)
    {d : A} (hc : clears O f t n d) (w : Fin n → A) (hw : ∀ i, (H *ᵥ w) i ∈ O)
    (j : Fin n) (hu : ∀ i, j < i → w i ∈ O) : d * w j ∈ O := by
  let e := fun i => m j - 1 - m i
  obtain ⟨c,hc,u,hu',he,ha⟩ := hc w e
  have aux (i : Fin n) : ∃ a : F, c * w i - f a * (t^(e i) : Aˣ).val ∈ O := by
    rcases le_or_gt i j with hle | hlt
    · exact ha i (by have := hm hle; unfold e; omega)
    · exact ⟨0,by rw [map_zero,zero_mul,sub_zero]; exact O.mul_mem hc (hu i hlt)⟩
  choose a ha using aux
  let v := liftColumn f t m j a
  have hy (i : Fin n) : (H *ᵥ (c • w - v)) i ∈ O :=
    by
      unfold Matrix.mulVec dotProduct
      exact O.sum_mem fun k _ => O.mul_mem (h i k) (ha k)
  have hz : a j = 0 := by
    apply ho
    intro i
    have h' := hy i
    rw [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h'
    have hh := O.sub_mem (O.mul_mem hc (hw i)) h'
    rwa [sub_sub_cancel] at hh
  have h' := ha j
  rw [hz,map_zero,zero_mul,sub_zero] at h'
  rw [he,mul_assoc]
  exact O.mul_mem hu' h'

theorem clear_all (h : clean O H) (ho : optimal O f t m H) (hm : Monotone m)
    {d : A} (hd : d ∈ O) (hc : clears O f t n d)
    (w : Fin n → A) (hw : ∀ i, (H *ᵥ w) i ∈ O) :
    ∀ j, d^n * w j ∈ O := by
  suffices aux : ∀ r : ℕ, ∀ j : Fin n, n ≤ j.val + r → d^r * w j ∈ O from
    fun j => aux n j (by omega)
  intro r
  induction r with
  | zero => intro j hj; omega
  | succ r ih =>
    intro j hj
    have hw' (i) : (H *ᵥ (d^r • w)) i ∈ O := by
      rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
      exact O.mul_mem (O.pow_mem hd r) (hw i)
    rw [pow_succ',mul_assoc]
    exact clear_at h ho hm hc _ hw' j (fun i hi => ih i (by omega))

theorem inverse_bound (n : ℕ) (hs : simultaneous O f t n) :
    ∃ d : Aˣ, ∀ (m : Fin n → ℤ) (H : GL (Fin n) A), Monotone m →
      clean O H.val → optimal O f t m H.val → clean O (d.val • H.inv) := by
  obtain ⟨d,hd,hc⟩ := hs
  refine ⟨d^n, fun m H hm h ho i j => ?_⟩
  rw [Units.val_pow_eq_pow_val]
  apply clear_all h ho hm hd hc (fun k => H.inv k j) _ i
  intro k
  change (H.val * H.inv) k j ∈ O
  rw [H.val_inv]
  exact clean_one O _ _

end
end AdelicHN

/-! ## Finite representatives for the rescaled lattices -/

namespace AdelicHN
open Matrix
open scoped Matrix
noncomputable section
variable {A F : Type} [CommRing A] [Field F] {n : ℕ} {O : Subring A}

lemma transition (d : Aˣ) (X Y : GL (Fin n) A) (h : clean O (d.val • Y.inv))
    (he : ∀ i j, d.inv * (X.val i j - Y.val i j) ∈ O) :
    clean O (X.val * Y.inv) := by
  have hx : clean O (d.inv • (X.val-Y.val)) := fun i j => he i j
  have hy := clean_mul O hx h
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,d.inv_val,one_smul,sub_mul,Y.val_inv] at hy
  have H : clean O (X.val * Y.inv - 1 + 1) :=
    fun i j => O.add_mem (hy i j) (clean_one O _ _)
  rwa [sub_add_cancel] at H

lemma finite_shapes (n : ℕ) (hc : finiteCoding O) (d : Aˣ) :
    ∃ S : Finset (GL (Fin n) A), ∀ X : GL (Fin n) A, clean O X.val →
      clean O (d.val • X.inv) → ∃ b ∈ S, ∃ k ∈ compactGroup O n, X⁻¹ = b * k := by
  classical
  obtain ⟨T,hT,c,he⟩ := hc d.inv
  let B := {X : GL (Fin n) A // clean O X.val ∧ clean O (d.val • X.inv)}
  let code := fun X : B => fun i j => c (X.val.val i j)
  choose rep hrep using fun t : Set.range code => t.property
  let b := fun t : Set.range code => (rep t).val⁻¹
  refine ⟨(Set.finite_range b).toFinset,fun X hx hd => ?_⟩
  let x : B := ⟨X,hx,hd⟩
  let t : Set.range code := ⟨code x,x,rfl⟩
  let Y := (rep t).val
  have hy : clean O Y.val := (rep t).property.1
  have eq (i j : Fin n) : c (Y.val i j) = c (X.val i j) := congrFun (congrFun (hrep t) i) j
  refine ⟨b t,Set.Finite.mem_toFinset _ |>.mpr ⟨t,rfl⟩,Y * X⁻¹,?_,(inv_mul_cancel_left Y X⁻¹).symm⟩
  rw [mem_compact]
  exact ⟨transition d Y X hd (fun i j => he _ _ (hy i j) (hx i j) (eq i j)),
    transition d X Y (rep t).property.2 (fun i j => he _ _ (hx i j) (hy i j) (eq i j).symm)⟩

theorem scaled_cover (n : ℕ) (hc : finiteCoding O) (f : F →+* A) (t : Aˣ)
    (hs : simultaneous O f t n)
    (init : ∀ g : GL (Fin n) A, ∃ (m : Fin n → ℤ) (γ : GL (Fin n) F),
      clean O (adjusted g f γ t m).val)
    (low : ∀ g : GL (Fin n) A, ∃ z : ℤ, ∀ (m : Fin n → ℤ) (γ : GL (Fin n) F),
      clean O (adjusted g f γ t m).val → ∀ i, z ≤ m i) :
    ∃ S : Finset (GL (Fin n) A), ∀ g : GL (Fin n) A,
      ∃ (m : Fin n → ℤ) (γ : GL (Fin n) F), Monotone m ∧ clean O (adjusted g f γ t m).val ∧
        ∃ b ∈ S, ∃ k ∈ compactGroup O n, g = GeneralLinearGroup.map f γ * scaleDiag t m * b * k := by
  obtain ⟨d,hd⟩ := inverse_bound n hs
  obtain ⟨S,hS⟩ := finite_shapes n hc d
  refine ⟨S,fun g => ?_⟩
  obtain ⟨m,γ,hm,h,hl⟩ := least_frame O g f t (init g) (low g)
  obtain ⟨b,hb,k,hk,he⟩ := hS _ h (hd m _ hm h (least_optimal h hl))
  refine ⟨m,γ,hm,h,b,hb,k,hk,?_⟩
  rw [mul_assoc _ b k,← he]
  unfold adjusted
  group

end
end AdelicHN

/-! ## Construction of the first integral basis and of multipliers -/

namespace AdelicHN
open Matrix IsDedekindDomain WithZero
open scoped Matrix WithZero
noncomputable section
variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]

lemma base_infinite (R F : Type) [CommRing R] [IsDedekindDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] [Infinite F] : Infinite R := by
  refine ⟨fun h => ?_⟩
  suffices Finite F from Infinite.not_finite this
  apply Finite.of_surjective (fun p : R × R => algebraMap R F p.1 / algebraMap R F p.2)
  intro z
  obtain ⟨x,y,_,e⟩ := IsFractionRing.div_surjective R z
  exact ⟨(x,y),e⟩

lemma ad_multipliers [Infinite F] : multipliers (integers R S F) := by
  have := base_infinite R F
  have := base_infinite S F
  let x := fun i => algebraMap R F (Infinite.natEmbedding R i)
  let y := fun i => algebraMap S F (Infinite.natEmbedding S i)
  let b := fun i => ((diag R S (x i)).1,(diag R S (y i)).2)
  refine ⟨b,fun i => ⟨fun p => p.coe_algebraMap_mem R F _,fun p => p.coe_algebraMap_mem S F _⟩,
    fun i j h => ?_⟩
  have hx : x i - x j ≠ 0 := sub_ne_zero.mpr
    ((IsFractionRing.injective R F).comp (Infinite.natEmbedding R).injective |>.ne h)
  have hy : y i - y j ≠ 0 := sub_ne_zero.mpr
    ((IsFractionRing.injective S F).comp (Infinite.natEmbedding S).injective |>.ne h)
  have h1 : IsUnit (diag R S (x i - x j)) := (isUnit_iff_ne_zero.mpr hx).map _
  have h2 : IsUnit (diag R S (y i - y j)) := (isUnit_iff_ne_zero.mpr hy).map _
  rw [map_sub] at h1 h2
  exact (unit_criterion _).mpr ⟨((unit_criterion _).mp h1).1,
    ((unit_criterion _).mp h2).2.1, ((unit_criterion _).mp h1).2.2⟩

lemma many_poles {I : Type} [Fintype I] (x : I → FiniteAdeleRing R F) :
    ∃ u : Fˣ, ∀ i p, Valued.v (x i p * algebraMap F (p.adicCompletion F) u.val) ≤ 1 := by
  classical
  choose a ha hv using fun i => clear_poles R F (x i)
  let z := ∏ i, a i
  have hz : algebraMap R F z ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
    (Finset.prod_ne_zero_iff.mpr (fun i _ => ha i))
  refine ⟨Units.mk0 _ hz, fun i p => ?_⟩
  change Valued.v (x i p * algebraMap F (p.adicCompletion F) (algebraMap R F (∏ j, a j))) ≤ 1
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i),map_mul (algebraMap R F),
    map_mul (algebraMap F (p.adicCompletion F)),← mul_assoc,mul_comm (x i p),map_mul]
  exact (mul_le_of_le_one_right zero_le (p.coe_algebraMap_mem R F _)).trans (hv i p)

lemma start_frame [Finite (HeightOneSpectrum S)] {n : ℕ}
    {t : (Adele R S F)ˣ} (ht : uniformScale t) (g : GL (Fin n) (Adele R S F)) :
    ∃ (m : Fin n → ℤ) (γ : GL (Fin n) F),
      clean (integers R S F) (adjusted g (diag R S) γ t m).val := by
  classical
  obtain ⟨u,hu⟩ := many_poles (fun i : Fin n × Fin n => (g.inv i.1 i.2).1)
  let γ := torus (fun _ : Fin n => u)
  let X := g.inv * γ.val.map (diag R S)
  have hx (i j) : X i j = g.inv i j * diag R S u.val := by
    change (g.inv * (Matrix.diagonal (fun _ : Fin n => u.val)).map (diag R S)) i j = _
    rw [Matrix.diagonal_map (map_zero _),Matrix.mul_diagonal]
  let _ := Fintype.ofFinite (HeightOneSpectrum S)
  let v := fun a : (Fin n × Fin n) × HeightOneSpectrum S =>
    (Valued.v (placeInf a.2 (X a.1.1 a.1.2))).log
  let s := insert (0 : ℤ) (Finset.univ.image v)
  let M := s.max' (Finset.insert_nonempty 0 _)
  have hm : 0 ≤ M := Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
  obtain ⟨hf,hi⟩ := ht.pow M hm
  refine ⟨fun _ => M,γ,fun i j => ?_⟩
  rw [adjusted_entry]
  change X i j * (t^M : (Adele R S F)ˣ).val ∈ _
  rw [mem_integers]
  constructor
  · intro p
    rw [map_mul,hf,mul_one,hx]
    exact hu (i,j) p
  · intro p
    have he : Valued.v (placeInf p (X i j)) ≤ exp M :=
      le_exp_of_log_le (Finset.le_max' s (v ((i,j),p))
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩)))
    rw [map_mul,map_mul,hi]
    apply le_trans (mul_le_mul_of_nonneg_right he zero_le)
    rw [← exp_add,add_neg_cancel,exp_zero]

end
end AdelicHN

/-! ## Determinants and the degree of the full space -/

namespace AdelicHN
open Matrix Module IsDedekindDomain WithZero
open scoped Matrix WithZero
noncomputable section
variable {F K A : Type} [Field F] [Field K] [CommRing A] {n : ℕ}
def stdBasis (F : Type) [Field F] (n : ℕ) : Basis (Fin n) F (⊤ : Space F n) :=
  (Pi.basisFun F (Fin n)).map (Submodule.topEquiv.symm)

lemma std_cols : cols (stdBasis F n) = 1 := by
  ext i j
  change Pi.basisFun F (Fin n) j i = (1 : Mat n F) i j
  simp [Pi.basisFun_apply, Pi.single_apply,Matrix.one_apply]

lemma std_cost (f : F →+* K) (g : GL (Fin n) K) (v : Valuation K ℤᵐ⁰) :
    cost (stdBasis F n) f g v = -(v g.val.det).log := by
  apply cost_eq
  intro y
  rw [mulVec_mulVec,chart,std_cols,Matrix.map_one _ (map_zero f) (map_one f),
    Matrix.mul_one,g.inv_val,one_mulVec]

def logDet (p : A →+* K) (v : Valuation K ℤᵐ⁰) (g : GL (Fin n) A) :=
  (v (p g.val.det)).log

lemma logDet_mul (p : A →+* K) (v : Valuation K ℤᵐ⁰) (g b : GL (Fin n) A) :
    logDet p v (g*b) = logDet p v g + logDet p v b := by
  have h (x : GL (Fin n) A) : v (p x.val.det) ≠ 0 :=
    v.ne_zero_iff.mpr ((GeneralLinearGroup.det x).isUnit.map p).ne_zero
  unfold logDet
  rw [Units.val_mul,det_mul,map_mul,map_mul,WithZero.log_mul (h g) (h b)]

lemma det_scale (t : Aˣ) (m : Fin n → ℤ) :
    (scaleDiag t m).val.det = (t^(∑ i, m i) : Aˣ).val := by
  change (Matrix.diagonal (fun i => (t^m i : Aˣ).val)).det = _
  rw [det_diagonal]
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,zpow_add,Units.val_mul,ih]

lemma logDet_compact (p : A →+* K) (v : Valuation K ℤᵐ⁰) {O : Subring A}
    (h : ∀ x ∈ O, v (p x) ≤ 1) {k : GL (Fin n) A} (hk : k ∈ compactGroup O n) :
    logDet p v k = 0 := by
  obtain ⟨hv,hi⟩ := (mem_compact O k).mp hk
  have H (X : Mat n A) (hx : clean O X) : v (p X.det) ≤ 1 := by
    rw [p.map_det]
    exact integralDet v (fun i j => h _ (hx i j))
  have e : v (p k.val.det) = 1 := by
    refine le_antisymm (H _ hv) ?_
    calc
      1 = v (p k.val.det) * v (p k.inv.det) := by
        rw [← map_mul,← map_mul,← det_mul,k.val_inv,det_one,map_one,map_one]
      _ ≤ _ := mul_le_of_le_one_right zero_le (H _ hi)
  rw [logDet,e,log_one]

variable {R S : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
variable (q : HeightOneSpectrum R → ℕ) (t : HeightOneSpectrum S → ℕ)

def ldFin (g : GL (Fin n) (Adele R S F)) (p : HeightOneSpectrum R) := logDet (placeFin p) Valued.v g
def ldInf (g : GL (Fin n) (Adele R S F)) (p : HeightOneSpectrum S) := logDet (placeInf p) Valued.v g
def volumeDeg (g : GL (Fin n) (Adele R S F)) :=
  (∑' p, (q p : ℤ) * ldFin g p) + (∑' p, (t p : ℤ) * ldInf g p)

lemma ldFin_eq (g : GL (Fin n) (Adele R S F)) (p : HeightOneSpectrum R) :
    atFin (stdBasis F n) g p = -ldFin g p := by
  unfold atFin ldFin logDet
  rw [std_cost,(placeFin p).map_det]
  rfl

lemma ldInf_eq (g : GL (Fin n) (Adele R S F)) (p : HeightOneSpectrum S) :
    atInf (stdBasis F n) g p = -ldInf g p := by
  unfold atInf ldInf logDet
  rw [std_cost,(placeInf p).map_det]
  rfl

lemma ldFin_finite (g : GL (Fin n) (Adele R S F)) :
    Function.HasFiniteSupport (ldFin g) := by
  have h := cost_finite (stdBasis F n) g
  exact h.subset (fun p hp he => hp (neg_eq_zero.mp ((ldFin_eq g p).symm.trans he)))

lemma top_eq [Finite (HeightOneSpectrum S)] (hp : ProductFormula q t F)
    (g : GL (Fin n) (Adele R S F)) : degree q t g ⊤ = volumeDeg q t g := by
  rw [degree_of_basis q t hp g (stdBasis F n)]
  simp only [amount,ldFin_eq,ldInf_eq,mul_neg,tsum_neg,neg_neg,sub_neg_eq_add,volumeDeg]

lemma volume_mul [Finite (HeightOneSpectrum S)] (a b : GL (Fin n) (Adele R S F)) :
    volumeDeg q t (a*b) = volumeDeg q t a + volumeDeg q t b := by
  unfold volumeDeg
  rw [changeSum q (ldFin a) (ldFin (a*b)) (ldFin b) (ldFin_finite a) (ldFin_finite b)
    (fun _ => logDet_mul _ _ _ _),
    changeSum t (ldInf a) (ldInf (a*b)) (ldInf b) (Set.toFinite _) (Set.toFinite _)
    (fun _ => logDet_mul _ _ _ _)]
  omega

lemma volume_rat (hp : ProductFormula q t F) (γ : GL (Fin n) F) :
    volumeDeg q t (GeneralLinearGroup.map (diag R S) γ) = 0 := by
  have e : (GeneralLinearGroup.map (diag R S) γ).val.det = diag R S γ.val.det :=
    ((diag R S).map_det _).symm
  simp only [volumeDeg,ldFin,ldInf,logDet,e]
  exact hp γ.val.det (GeneralLinearGroup.det γ).ne_zero

lemma volume_scale [Finite (HeightOneSpectrum S)] {u : (Adele R S F)ˣ} (hu : uniformScale u)
    (m : Fin n → ℤ) : volumeDeg q t (scaleDiag u m) = -(delta t * ∑ i, m i) := by
  have ef (p : HeightOneSpectrum R) : ldFin (scaleDiag u m) p = 0 := by
    unfold ldFin logDet
    rw [det_scale,val_zpow Valued.v (placeFin p) u 0 (by rw [hu.1,map_one,exp_zero]),mul_zero,log_exp]
  have ei (p : HeightOneSpectrum S) : ldInf (scaleDiag u m) p = -(∑ i, m i) := by
    unfold ldInf logDet
    rw [det_scale,val_zpow Valued.v (placeInf p) u (-1) (hu.2 p),mul_neg_one,log_exp]
  let _ := Fintype.ofFinite (HeightOneSpectrum S)
  simp only [volumeDeg,ef,ei,mul_zero,tsum_zero,zero_add,delta,tsum_fintype,Finset.sum_mul,
    mul_neg,Finset.sum_neg_distrib]

lemma volume_unit {k : GL (Fin n) (Adele R S F)} (hk : k ∈ compactGroup (integers R S F) n) :
    volumeDeg q t k = 0 := by
  have ef (p : HeightOneSpectrum R) : ldFin k p = 0 :=
    logDet_compact (O := integers R S F) (placeFin p) Valued.v (fun _ hx => hx.1 p) hk
  have ei (p : HeightOneSpectrum S) : ldInf k p = 0 :=
    logDet_compact (O := integers R S F) (placeInf p) Valued.v (fun _ hx => hx.2 p) hk
  simp [volumeDeg,ef,ei]

end
end AdelicHN

/-! ## The global lattice bound -/

namespace AdelicHN
open Matrix IsDedekindDomain WithZero
open scoped Matrix WithZero
noncomputable section
variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
  [Finite (HeightOneSpectrum S)]
  (q : HeightOneSpectrum R → ℕ) (t : HeightOneSpectrum S → ℕ)

theorem all_lower {n : ℕ} (hp : ProductFormula q t F) (hd : 0 < delta t)
    {u : (Adele R S F)ˣ} (hu : uniformScale u) (g : GL (Fin n) (Adele R S F)) :
    ∃ z : ℤ, ∀ (m : Fin n → ℤ) (γ : GL (Fin n) F),
      clean (integers R S F) (adjusted g (diag R S) γ u m).val → ∀ i, z ≤ m i := by
  obtain ⟨M,hM⟩ := degree_bdd q t hp g
  refine ⟨-(max 0 M),fun m γ h i => ?_⟩
  have hi : integralFrame g γ u m := h
  obtain ⟨W,_,_,hw⟩ := frame_line q t hp hu hi i
  have he := hw.trans (hM ⟨W,rfl⟩)
  by_cases hmi : 0 ≤ m i
  · omega
  have H := mul_le_mul_of_nonpos_right (show 1 ≤ delta t by omega) (show m i ≤ 0 by omega)
  rw [one_mul] at H
  omega

set_option maxHeartbeats 500000 in
theorem lattice_reduction [Infinite F] (n : ℕ) (hp : ProductFormula q t F) (hd : 0 < delta t)
    (hr : finiteResidues R) (hs : finiteResidues S) (hpart : partProperty R S F)
    {u : (Adele R S F)ˣ} (hu : uniformScale u) : frameProperty n u (degree q t) := by
  classical
  have hc : finiteCoding (integers R S F) := ad_coding hr hs
  have hu' : u.val ∈ integers R S F := by
    rw [mem_integers]
    refine ⟨fun p => ?_,fun p => ?_⟩
    · rw [hu.1,map_one]
    · rw [hu.2,exp_le_one_iff]; decide
  have hsim := simultaneous_of_coding hc ad_multipliers (scale_approx hpart hu) hu' n
  obtain ⟨B,hB⟩ := scaled_cover n hc (diag R S) u hsim (start_frame hu) (all_lower q t hp hd hu)
  let T := insert (0 : ℤ) (B.image (volumeDeg q t))
  let C := T.max' (Finset.insert_nonempty _ _)
  refine ⟨B,delta t,C,hd,fun g => ?_⟩
  obtain ⟨m,γ,hm,hi,b,hb,k,hk,e⟩ := hB g
  refine ⟨m,hm,frame_line q t hp (γ := γ) hu hi,?_,_,⟨γ,rfl⟩,b,hb,k,hk,e⟩
  have hb' : volumeDeg q t b ≤ C := Finset.le_max' T _
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b,hb,rfl⟩))
  rw [top_eq q t hp,e,volume_mul,volume_mul,volume_mul,volume_unit q t hk,
    volume_rat q t hp,volume_scale q t hu]
  omega

end
end AdelicHN

/-! ## Finite residue rings and positive weight at infinity -/

namespace AdelicHN
open IsDedekindDomain Module
open scoped Polynomial
noncomputable section
variable {R : Type} [CommRing R] [IsDedekindDomain R]

lemma finite_of_powers [Infinite R] {q : ℕ} (hq : 1 < q)
    (h : ∀ I : Ideal R, I ≠ ⊥ → ∃ m : ℕ, I.absNorm = q^m) : finiteResidues R := by
  intro a ha
  obtain ⟨m,he⟩ := h (Ideal.span ({a} : Set R)) (by simpa using ha)
  apply Nat.finite_of_card_ne_zero
  rw [← Ideal.absNorm_eq_natCard,he]
  exact pow_ne_zero _ (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hq))

omit [IsDedekindDomain R] in
lemma positive_delta [Finite (HeightOneSpectrum R)] (t : HeightOneSpectrum R → ℕ)
    (f : HeightOneSpectrum R → ℤ) (h : (∑' p, (t p : ℤ) * f p) ≠ 0) : 0 < delta t := by
  classical
  have hn : ∃ p, 0 < t p := by
    by_contra! he
    apply h
    have hh (p) : t p = 0 := Nat.eq_zero_of_le_zero (he p)
    simp [hh]
  obtain ⟨p,hp⟩ := hn
  let _ := Fintype.ofFinite (HeightOneSpectrum R)
  rw [delta,tsum_fintype]
  exact lt_of_lt_of_le (Nat.cast_pos.mpr hp)
    (Finset.single_le_sum (f := fun i => (t i : ℤ)) (fun i _ => Int.natCast_nonneg _) (Finset.mem_univ p))

variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k[X] F] [Algebra (RatFunc k) F]
  [IsScalarTower k[X] (RatFunc k) F] [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
  [DecidableEq (RatFunc k)] (S : Subring F) [IsDedekindDomain S] [IsFractionRing S F]
  (hS : ∀ x : F, x ∈ S ↔ IsIntegral (RatFunc.inftyValuation k).valuationSubring x)

omit [DecidableEq (RatFunc k)] in
theorem fin_residues : finiteResidues (FunctionField.ringOfIntegers k F) := by
  have : Infinite F := Infinite.of_injective _ (FunctionField.algebraMap_injective k F)
  have := base_infinite (FunctionField.ringOfIntegers k F) F
  exact finite_of_powers (Fintype.one_lt_card (α := k))
    (residuePowers (R := k[X]) (K := RatFunc k) (F := F)
      (FunctionField.ringOfIntegers k F) RatFunc.intDegree (polynomialPower k))

set_option maxHeartbeats 450000 in
omit [Algebra k[X] F] [IsScalarTower k[X] (RatFunc k) F] in
include hS in
theorem inf_residues : finiteResidues S := by
  have : IsDiscreteValuationRing (VR k) := discrete_infty k
  have : Infinite (VR k) := infinite_infty k
  let f : VR k →+* S := (algebraMap (VR k) F).codRestrict S
    (fun a => (hS _).mpr isIntegral_algebraMap)
  let _ := f.toAlgebra
  have : IsScalarTower (VR k) S F := IsScalarTower.of_algebraMap_eq' rfl
  have : IsIntegralClosure S (VR k) F := by
    refine ⟨Subtype.val_injective,fun {x} => ?_⟩
    rw [← hS]
    exact ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
  have : Infinite (RatFunc k) := Infinite.of_injective _ (IsFractionRing.injective k[X] (RatFunc k))
  have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc k) F).injective
  have := base_infinite S F
  exact finite_of_powers (Fintype.one_lt_card (α := k))
    (residuePowers (R := VR k) (K := RatFunc k) (F := F) S (fun a => -a.intDegree)
      (fun x hx => by
        obtain ⟨m,he,hm⟩ := infinityPower k x hx
        exact ⟨m,(Ideal.absNorm_eq_natCard _).trans he,hm⟩))

omit [Algebra k[X] F] [IsScalarTower k[X] (RatFunc k) F] in
include hS in
theorem weight_pos : 0 < delta (weight (S := S) (Fintype.card k)) := by
  have := infFinite S hS
  have hx : algebraMap (RatFunc k) F RatFunc.X ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (RatFunc k) F).injective).mpr RatFunc.X_ne_zero
  apply positive_delta _ (princ (algebraMap (RatFunc k) F RatFunc.X))
  change total _ (algebraMap (RatFunc k) F RatFunc.X) ≠ 0
  rw [infinite_total k F S hS hx,neg_neg,Algebra.norm_algebraMap,← RatFunc.algebraMap_X,
    ← map_pow,RatFunc.intDegree_polynomial,Polynomial.natDegree_X_pow]
  exact (Nat.cast_pos.mpr (Module.finrank_pos (R := RatFunc k) (M := F))).ne'

end
end AdelicHN
