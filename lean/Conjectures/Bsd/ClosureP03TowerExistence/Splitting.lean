import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.Shapes

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from EC/AG/Split.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

open Space

variable {m n p q : Type}

namespace Mat

open scoped Matrix

section

variable {R S : Type*} [CommRing R] [CommRing S] {F : Type*}
  [FunLike F R S] [RingHomClass F R S]

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
  {f : Matrix n m R} {g : Matrix p n R}

def SplitMono (f : Matrix n m R) := ∃ r : Matrix m n R, r * f = 1

def SplitEpi (f : Matrix n m R) := ∃ s : Matrix m n R, f * s = 1

def Split (f : Matrix n m R) (g : Matrix p n R) :=
  g * f = 0 ∧ ∃ (r : Matrix m n R) (s : Matrix n p R), r*f=1 ∧ g*s=1 ∧ f*r+s*g=1

lemma Split.zero (h : Split f g) : g * f = 0 := h.1

lemma Split.mono (h : Split f g) : SplitMono f := let ⟨_,_,e,_⟩ := h.2; ⟨_,e⟩

lemma Split.epi (h : Split f g) : SplitEpi g := let ⟨_,_,_,e,_⟩ := h.2; ⟨_,e⟩

lemma SplitMono.map (h : SplitMono f) (φ : F) : SplitMono (f.map φ) :=
  let ⟨r,e⟩ := h
  ⟨r.map φ, by rw [← Matrix.map_mul, e, map_one]⟩

lemma SplitEpi.map (h : SplitEpi f) (φ : F) : SplitEpi (f.map φ) :=
  let ⟨s,e⟩ := h
  ⟨s.map φ, by rw [← Matrix.map_mul, e, map_one]⟩

lemma Split.map (h : Split f g) (φ : F) : Split (f.map φ) (g.map φ) := by
  obtain ⟨h,r,s,u,v,w⟩ := h
  refine ⟨?_,r.map φ,s.map φ,?_,?_,?_⟩ <;>
    simp only [← Matrix.map_mul, ← map_add, h, u, v, w, map_zero, map_one]

lemma SplitMono.cancel (h : SplitMono f) {a b : Matrix m p R} (e : f*a=f*b) : a=b :=
  let ⟨r,s⟩ := h
  by simpa only [← Matrix.mul_assoc, s, Matrix.one_mul] using congrArg (r * ·) e

lemma SplitEpi.cancel (h : SplitEpi f) {a b : Matrix p n R} (e : a*f=b*f) : a=b :=
  let ⟨r,s⟩ := h
  by simpa only [Matrix.mul_assoc, s, Matrix.mul_one] using congrArg (· * r) e

lemma SplitMono.transpose (h : SplitMono f) : SplitEpi fᵀ :=
  let ⟨r,s⟩ := h
  ⟨rᵀ, by rw [← Matrix.transpose_mul, s, Matrix.transpose_one]⟩

lemma SplitEpi.transpose (h : SplitEpi f) : SplitMono fᵀ :=
  let ⟨r,s⟩ := h
  ⟨rᵀ, by rw [← Matrix.transpose_mul, s, Matrix.transpose_one]⟩

lemma Split.transpose (h : Split f g) : Split gᵀ fᵀ := by
  obtain ⟨h,r,s,u,v,w⟩ := h
  rw [add_comm] at w
  refine ⟨?_,sᵀ,rᵀ,?_,?_,?_⟩ <;>
    simp only [← Matrix.transpose_mul, ← Matrix.transpose_add, h, u, v, w,
      Matrix.transpose_zero, Matrix.transpose_one]

lemma SplitMono.mul (h : SplitMono g) (k : SplitMono f) : SplitMono (g*f) := by
  obtain ⟨r,e⟩ := h
  obtain ⟨s,d⟩ := k
  exact ⟨s*r, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc r, e, Matrix.one_mul, d]⟩

lemma SplitEpi.mul (h : SplitEpi g) (k : SplitEpi f) : SplitEpi (g*f) := by
  obtain ⟨r,e⟩ := h
  obtain ⟨s,d⟩ := k
  exact ⟨s*r, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc f, d, Matrix.one_mul, e]⟩

lemma SplitMono.of_mul (h : SplitMono (g*f)) : SplitMono f :=
  let ⟨r,e⟩ := h; ⟨r*g, by rw [Matrix.mul_assoc, e]⟩

lemma SplitEpi.of_mul (h : SplitEpi (g*f)) : SplitEpi g :=
  let ⟨s,e⟩ := h; ⟨f*s, by rw [← Matrix.mul_assoc, e]⟩

lemma SplitMono.of_unit {a : Matrix m m R} (h : IsUnit a) : SplitMono a := ⟨_,inv_mul h⟩

lemma SplitEpi.of_unit {a : Matrix m m R} (h : IsUnit a) : SplitEpi a := ⟨_,mul_inv h⟩

lemma SplitMono.unit {a : Matrix m m R} (h : SplitMono a) : IsUnit a :=
  let ⟨_,e⟩ := h; ⟨⟨_,_,mul_eq_one_comm.mp e,e⟩,rfl⟩

lemma SplitEpi.unit {a : Matrix m m R} (h : SplitEpi a) : IsUnit a :=
  let ⟨_,e⟩ := h; ⟨⟨_,_,e,mul_eq_one_comm.mp e⟩,rfl⟩

lemma Split.lift (h : Split f g) {a : Matrix n q R} (ha : g*a=0) :
    ∃ b : Matrix m q R, f*b=a := by
  obtain ⟨_,r,s,_,_,e⟩ := h
  refine ⟨r*a, ?_⟩
  simpa only [Matrix.add_mul, Matrix.mul_assoc, ha, Matrix.mul_zero, add_zero, Matrix.one_mul]
    using congrArg (· * a) e

lemma Split.desc (h : Split f g) {a : Matrix q n R} (ha : a*f=0) :
    ∃ b : Matrix q p R, b*g=a := by
  obtain ⟨_,r,s,_,_,e⟩ := h
  refine ⟨a*s, ?_⟩
  simpa only [Matrix.mul_add, ← Matrix.mul_assoc, ha, Matrix.zero_mul, zero_add, Matrix.mul_one]
    using congrArg (a * ·) e

lemma Split.of_diag (h : g*f=0) (mo : SplitMono f) (e : SplitEpi g)
    {r : Matrix m n R} {s : Matrix n p R} (k : f*r+s*g=1) : Split f g := by
  refine ⟨h,r,s,mo.cancel ?_,e.cancel ?_,k⟩
  · simpa only [Matrix.add_mul, Matrix.mul_assoc, h, Matrix.mul_zero, add_zero,
      Matrix.one_mul, Matrix.mul_one] using congrArg (· * f) k
  · simpa only [Matrix.mul_add, ← Matrix.mul_assoc, h, Matrix.zero_mul, zero_add,
      Matrix.one_mul, Matrix.mul_one] using congrArg (g * ·) k

lemma SplitMono.card [Nontrivial R] (h : SplitMono f) :
    Fintype.card m ≤ Fintype.card n := by
  obtain ⟨r,e⟩ := h
  apply card_le_of_injective R (Matrix.toLin' f)
  apply Function.LeftInverse.injective (g := Matrix.toLin' r)
  intro x
  rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, e, Matrix.toLin'_one, LinearMap.id_apply]

lemma SplitEpi.card [Nontrivial R] (h : SplitEpi f) :
    Fintype.card n ≤ Fintype.card m := h.transpose.card

lemma Split.diag_zero {r : Matrix m n R} {s : Matrix n p R} (e : r*f=1) (d : g*s=1)
    (k : f*r+s*g=1) : r*s=0 := by
  apply SplitMono.cancel (show SplitMono f from ⟨_,e⟩)
  simpa only [Matrix.add_mul, Matrix.mul_assoc, d, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, add_eq_right] using congrArg (· * s) k

lemma Split.card [Nontrivial R] (h : Split f g) :
    Fintype.card n = Fintype.card m + Fintype.card p := by
  obtain ⟨h,r,s,e,d,k⟩ := h
  rw [← Fintype.card_sum]
  apply le_antisymm
  · exact SplitEpi.card (f := f.fromCols s) ⟨r.fromRows g,
      (Matrix.fromCols_mul_fromRows ..).trans k⟩
  · apply SplitMono.card (f := f.fromCols s)
    exact ⟨r.fromRows g, by rw [Matrix.fromRows_mul_fromCols, h, e, d, diag_zero e d k,
      Matrix.fromBlocks_one]⟩

lemma Split.of_card (h : g*f=0) (m' : SplitMono f) (p' : SplitEpi g)
    (c : Fintype.card n = Fintype.card m + Fintype.card p) : Split f g := by
  rw [← Fintype.card_sum] at c
  obtain ⟨r,e⟩ := m'
  obtain ⟨s,d⟩ := p'
  let r' := r - (r*s)*g
  have e' : r'*f=1 := by rw [Matrix.sub_mul, e, Matrix.mul_assoc _ g, h, Matrix.mul_zero, sub_zero]
  have z : r'*s=0 := by rw [Matrix.sub_mul, Matrix.mul_assoc _ g, d, Matrix.mul_one, sub_self]
  refine ⟨h,r',s,e',d,?_⟩
  rw [← Matrix.fromCols_mul_fromRows,
    Matrix.fromCols_mul_fromRows_eq_one_comm (Fintype.equivOfCardEq c),
    Matrix.fromRows_mul_fromCols, e', z, h, d, Matrix.fromBlocks_one]

lemma split_iff : Split f g ↔ g*f=0 ∧ SplitMono f ∧ SplitEpi g ∧
    (Nontrivial R → Fintype.card n = Fintype.card m + Fintype.card p) := by
  constructor
  · exact fun h => ⟨h.zero,h.mono,h.epi,fun _ => h.card⟩
  · rintro ⟨h,m',e,c⟩
    cases subsingleton_or_nontrivial R
    · exact ⟨h,0,0,Subsingleton.elim .., Subsingleton.elim .., Subsingleton.elim ..⟩
    exact Split.of_card h m' e (c ‹_›)

lemma SplitEpi.ker_local [IsLocalRing R] (h : SplitEpi g) :
    ∃ i : Matrix n (Fin (Fintype.card n - Fintype.card p)) R, Split i g := by
  suffices ∃ k, ∃ i : Matrix n (Fin k) R, Split i g by
    obtain ⟨k,i,hi⟩ := this
    rw [hi.card, Fintype.card_fin, Nat.add_sub_cancel]
    exact ⟨_,hi⟩
  obtain ⟨s,e⟩ := h
  let G := Matrix.toLin' g
  let D := Matrix.toLin' s
  have ed (x) : G (D x) = x := by
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, e, Matrix.toLin'_one, LinearMap.id_apply]
  let K := LinearMap.ker G
  let r := LinearMap.codRestrict K (LinearMap.id - D ∘ₗ G) (fun x => by
    change G (x - D (G x)) = 0; rw [map_sub, ed, sub_self])
  have er (x : K) : r x = x := by
    apply Subtype.ext
    change x.val - D (G x) = _
    rw [show G x = 0 from x.property, root_map_zero, sub_zero]
  have := Module.Projective.of_split K.subtype r (LinearMap.ext er)
  have := Module.Finite.of_surjective r (fun x => ⟨_,er x⟩)
  have : Module.Free R K := Module.free_of_flat_of_isLocalRing
  let b := (Module.finBasis R K).equivFun
  obtain ⟨i,ei⟩ := Matrix.toLin'.surjective (K.subtype ∘ₗ b.symm.toLinearMap)
  obtain ⟨j,ej⟩ := Matrix.toLin'.surjective (b.toLinearMap ∘ₗ r)
  refine ⟨_,i,?_,j,s,?_,e,?_⟩ <;>
    apply Matrix.toLin'.injective <;>
    simp only [root_map_zero, root_map_add, Matrix.toLin'_one, Matrix.toLin'_mul, ei, ej] <;>
    refine LinearMap.ext fun x => ?_
  · exact (b.symm x).property
  · change b (r (b.symm x)) = x
    rw [er, LinearEquiv.apply_symm_apply]
  · change (b.symm (b (r x))).val + D (G x) = x
    rw [LinearEquiv.symm_apply_apply]
    exact sub_add_cancel ..

lemma SplitEpi.of_local_map (φ : F) [IsLocalHom φ] (surj : Function.Surjective φ)
    (h : SplitEpi (f.map φ)) : SplitEpi f := by
  obtain ⟨s,e⟩ := h
  choose t ht using fun i j => surj (s i j)
  suffices IsUnit (f * Matrix.of t) from (SplitEpi.of_unit this).of_mul
  rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff φ]
  have e' : (f * Matrix.of t).map φ = 1 := by
    rw [Matrix.map_mul, show (Matrix.of t).map φ = _ from Matrix.ext ht, e]
  convert isUnit_one (M := S)
  exact ((φ : R →+* S).map_det _).trans ((congrArg Matrix.det e').trans Matrix.det_one)

lemma SplitMono.of_local_map (φ : F) [IsLocalHom φ] (surj : Function.Surjective φ)
    (h : SplitMono (f.map φ)) : SplitMono f :=
  (SplitEpi.of_local_map (f := fᵀ) φ surj h.transpose).transpose

lemma splitEpi_iff_surjective : SplitEpi f ↔ Function.Surjective (Matrix.toLin' f) := by
  constructor
  · rintro ⟨s,e⟩ x
    exact ⟨Matrix.toLin' s x, by rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, e,
      Matrix.toLin'_one, LinearMap.id_apply]⟩
  · intro h
    obtain ⟨s,e⟩ := Module.projective_lifting_property (Matrix.toLin' f) LinearMap.id h
    obtain ⟨s,rfl⟩ := Matrix.toLin'.surjective s
    exact ⟨s, Matrix.toLin'.injective (by rw [Matrix.toLin'_mul, Matrix.toLin'_one, e])⟩

end

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

lemma splitMono_iff_injective {K : Type*} [Field K] {f : Matrix n m K} :
    SplitMono f ↔ Function.Injective (Matrix.toLin' f) := by
  constructor
  · rintro ⟨r,e⟩
    apply Function.LeftInverse.injective (g := Matrix.toLin' r)
    intro x
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, e, Matrix.toLin'_one, LinearMap.id_apply]
  · intro h
    obtain ⟨r,e⟩ := (Matrix.toLin' f).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr h)
    obtain ⟨r,rfl⟩ := Matrix.toLin'.surjective r
    exact ⟨r, Matrix.toLin'.injective (by rw [Matrix.toLin'_mul, Matrix.toLin'_one, e])⟩

variable {f : Matrix n m X.Fn} {g : Matrix p n X.Fn}

lemma splitMono_fn : SplitMono f ↔ ∀ ⦃R⦄ (x : X R), SplitMono (f.map (Fn.eval x)) := by
  refine ⟨fun h _ _ => h.map _, fun h => ?_⟩
  choose r e using h
  exact ⟨fn @r, fn_ext fun x => by rw [Matrix.map_mul, fn_eval, e, map_one]⟩

lemma splitEpi_fn : SplitEpi f ↔ ∀ ⦃R⦄ (x : X R), SplitEpi (f.map (Fn.eval x)) := by
  refine ⟨fun h _ _ => h.map _, fun h => ?_⟩
  choose s e using h
  exact ⟨fn @s, fn_ext fun x => by rw [Matrix.map_mul, fn_eval, e, map_one]⟩

lemma split_fn : Split f g ↔
    ∀ ⦃R⦄ (x : X R), Split (f.map (Fn.eval x)) (g.map (Fn.eval x)) := by
  refine ⟨fun h _ _ => h.map _, fun h => ?_⟩
  choose r s er es e using fun {R} (x : X R) => (h x).2
  refine ⟨fn_ext fun x => by rw [Matrix.map_mul, (h x).zero, map_zero],
    fn r, fn s, ?_, ?_, ?_⟩ <;>
    apply fn_ext <;> intro R x <;>
    simp only [Matrix.map_mul, fn_eval, map_add, map_one, er, es, e]

lemma SplitEpi.ker_fn (h : SplitEpi g) :
    ∃ i : Matrix n (Fin (Fintype.card n - Fintype.card p)) X.Fn, Split i g := by
  choose i e using fun {R} (x : X R) => (h.map (Fn.eval x)).ker_local
  exact ⟨fn i, split_fn.mpr (fun _ x => e x)⟩

end Mat

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/AG/Biprod.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

open Space

variable {m n p q : Type}

namespace Mat

variable {R S : Type*}

def row (f : Matrix n m R) (i : n) : Matrix Unit m R := .of fun _ j => f i j

def col (f : Matrix n m R) (j : m) : Matrix n Unit R := .of fun i _ => f i j

def rows (f : n → Matrix Unit m R) : Matrix n m R := .of fun i j => f i () j

def cols (f : m → Matrix n Unit R) : Matrix n m R := .of fun i j => f j i ()

section

variable (f : Matrix n m R)

@[simp] lemma row_apply (i u j) : row f i u j = f i j := rfl

@[simp] lemma col_apply (j i u) : col f j i u = f i j := rfl

@[simp] lemma rows_apply (x : n → Matrix Unit m R) (i j) : rows x i j = x i () j := rfl

@[simp] lemma cols_apply (x : m → Matrix n Unit R) (i j) : cols x i j = x j i () := rfl

@[simp] lemma rows_row : rows (row f) = f := rfl

@[simp] lemma cols_col : cols (col f) = f := rfl

@[simp] lemma row_rows (x : n → Matrix Unit m R) : row (rows x) = x := rfl

@[simp] lemma col_cols (x : m → Matrix n Unit R) : col (cols x) = x := rfl

lemma row_map (φ : R → S) (i) : row (f.map φ) i = (row f i).map φ := rfl

lemma col_map (φ : R → S) (j) : col (f.map φ) j = (col f j).map φ := rfl

end

lemma row_ext {f g : Matrix n m R} (h : ∀ i, row f i = row g i) : f = g :=
  congrArg rows (funext h)

lemma col_ext {f g : Matrix n m R} (h : ∀ j, col f j = col g j) : f = g :=
  congrArg cols (funext h)

variable [CommRing R]

section

variable [Fintype n] (g : Matrix p n R) (f : Matrix n m R)

lemma row_mul (i) : row (g*f) i = row g i * f := rfl

lemma col_mul (j) : col (g*f) j = g * col f j := rfl

lemma rows_mul (x : p → Matrix Unit n R) :
    rows x * f = rows (fun i => x i * f) := rfl

lemma mul_cols (x : m → Matrix n Unit R) :
    g * cols x = cols (fun j => g * x j) := rfl

lemma sum_col_mul_row : ∑ i, col g i * row f i = g*f := by
  ext; simp [Matrix.sum_apply, Matrix.mul_apply]

lemma cols_mul_rows (x : n → Matrix p Unit R) (y : n → Matrix Unit m R) :
    cols x * rows y = ∑ i, x i * y i :=
  (sum_col_mul_row (cols x) (rows y)).symm

end

def block (a : Matrix n m R) (b : Matrix q p R) : Matrix (n ⊕ q) (m ⊕ p) R :=
  Matrix.fromBlocks a 0 0 b

@[simp] lemma block_one [DecidableEq m] [DecidableEq p] :
    block (1 : Matrix m m R) (1 : Matrix p p R) = 1 := Matrix.fromBlocks_one

variable {i j : Type}

lemma block_mul [Fintype m] [Fintype p] (a : Matrix n m R) (b : Matrix q p R)
    (c : Matrix m i R) (d : Matrix p j R) :
    block a b * block c d = block (a*c) (b*d) := by simp [block, Matrix.fromBlocks_multiply]

lemma block_mul_fromRows [Fintype m] [Fintype p] (a : Matrix n m R) (b : Matrix q p R)
    (c : Matrix m i R) (d : Matrix p i R) :
    block a b * Matrix.fromRows c d = Matrix.fromRows (a*c) (b*d) := by
  simp [block, Matrix.fromBlocks_mul_fromRows]

lemma fromCols_mul_block [Fintype n] [Fintype q]
    (c : Matrix i n R) (d : Matrix i q R) (a : Matrix n m R) (b : Matrix q p R) :
    Matrix.fromCols c d * block a b = Matrix.fromCols (c*a) (d*b) := by
  simp [block, Matrix.fromCols_mul_fromBlocks]

lemma block_map [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (φ : F) (a : Matrix n m R) (b : Matrix q p R) :
    (block a b).map φ = block (a.map φ) (b.map φ) := by
  simp only [block, Matrix.fromBlocks_map, map_zero]

lemma block_smul (r : R) (a : Matrix n m R) (b : Matrix q p R) :
    r • block a b = block (r • a) (r • b) := by simp [block, Matrix.fromBlocks_smul]

lemma SplitMono.block [Fintype n] [DecidableEq m] [Fintype q] [DecidableEq p]
    {a : Matrix n m R} {b : Matrix q p R} (ha : SplitMono a) (hb : SplitMono b) :
    SplitMono (block a b) := by
  obtain ⟨c,h⟩ := ha; obtain ⟨d,k⟩ := hb
  exact ⟨Mat.block c d, by rw [block_mul, h, k, block_one]⟩

lemma SplitEpi.block [DecidableEq n] [Fintype m] [DecidableEq q] [Fintype p]
    {a : Matrix n m R} {b : Matrix q p R} (ha : SplitEpi a) (hb : SplitEpi b) :
    SplitEpi (block a b) := by
  obtain ⟨c,h⟩ := ha; obtain ⟨d,k⟩ := hb
  exact ⟨Mat.block c d, by rw [block_mul, h, k, block_one]⟩

section

variable [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]

lemma block_unit {a : Matrix m m R} {b : Matrix p p R}
    (ha : IsUnit a) (hb : IsUnit b) : IsUnit (block a b) :=
  ((SplitMono.of_unit ha).block (SplitMono.of_unit hb)).unit

lemma split_inl :
    Split (Matrix.fromRows (1 : Matrix m m R) (0 : Matrix p m R))
      (Matrix.fromCols (0 : Matrix p m R) (1 : Matrix p p R)) := by
  apply Split.of_card
  · simp [Matrix.fromCols_mul_fromRows]
  · exact ⟨Matrix.fromCols 1 0, by simp [Matrix.fromCols_mul_fromRows]⟩
  · exact ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩
  · exact Fintype.card_sum

lemma split_inr :
    Split (Matrix.fromRows (0 : Matrix m p R) (1 : Matrix p p R))
      (Matrix.fromCols (1 : Matrix m m R) (0 : Matrix m p R)) := by
  simpa [Matrix.transpose_fromRows, Matrix.transpose_fromCols]
    using (split_inl (m := m) (p := p) (R := R)).transpose

end

def perm (R : Type*) [CommRing R] [DecidableEq m] (e : m ≃ n) : Matrix n m R :=
  (1 : Matrix m m R).submatrix e.symm id

variable [DecidableEq m] (e : m ≃ n)

lemma perm_mul [Fintype m] (f : Matrix m p R) :
    perm R e * f = f.submatrix e.symm id := by
  ext; simp [perm, Matrix.mul_apply, Matrix.one_apply]

lemma mul_perm [Fintype n] (f : Matrix p n R) :
    f * perm R e = f.submatrix id e := by
  classical
  ext; simp [perm, Matrix.mul_apply, Matrix.one_apply, Equiv.symm_apply_eq]

lemma perm_map [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (φ : F) : (perm R e).map φ = perm S e := by
  change ((1 : Matrix m m R).map φ).submatrix _ _ = _
  rw [map_one]; rfl

lemma perm_symm_mul [DecidableEq n] [Fintype n] :
    perm R e.symm * perm R e = 1 := by
  rw [perm_mul]
  ext i j
  change (1 : Matrix m m R) (e.symm (e i)) j = _
  rw [Equiv.symm_apply_apply]

lemma perm_mul_symm [DecidableEq n] [Fintype m] :
    perm R e * perm R e.symm = 1 := perm_symm_mul e.symm

lemma reindex_unit [DecidableEq n] [Fintype m] [Fintype n]
    {a : Matrix m m R} (h : IsUnit a) : IsUnit (Matrix.reindex e e a) :=
  SplitMono.unit ⟨a⁻¹.submatrix e.symm e.symm, by
    rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, inv_mul h, Matrix.submatrix_one_equiv]⟩

end Mat

namespace Grid

variable {ι : Type} {R : ι → LR A} {S : LR A} (g : Grid R S)

lemma mat_block (a : ∀ i, Matrix n m (R i)) (b : ∀ i, Matrix q p (R i)) :
    g.mat (fun i => Mat.block (a i) (b i)) = Mat.block (g.mat a) (g.mat b) := by
  ext j k; cases j <;> cases k
  · rfl
  · exact map_zero g
  · exact map_zero g
  · rfl

lemma mat_submatrix (a : ∀ i, Matrix n m (R i)) (u : q → n) (v : p → m) :
    g.mat (fun i => (a i).submatrix u v) = (g.mat a).submatrix u v := rfl

end Grid

namespace Bundle

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

variable [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

variable {V : Bundle X m} {W : Bundle X n} {f : Matrix n m X.Fn}

lemma mem_from_free_iff_col :
    f ∈ (free X m).hom W ↔ ∀ j, Mat.col f j ∈ W.sects := by
  simp only [mem_from_free]
  exact ⟨fun h j _ t => congrArg (Mat.col · j) (h t), fun h _ t => Mat.col_ext (fun j => h j t)⟩

lemma mem_to_free_iff_row :
    f ∈ V.hom (free X n) ↔ ∀ i, Mat.row f i ∈ V.hom (free X Unit) := by
  simp only [mem_hom, free_act, Matrix.one_mul]
  exact ⟨fun h i _ t => congrArg (Mat.row · i) (h t), fun h _ t => Mat.row_ext (fun i => h i t)⟩

lemma cols_mem {a : m → Matrix n Unit X.Fn} (h : ∀ j, a j ∈ W.sects) :
    Mat.cols a ∈ (free X m).hom W := mem_from_free_iff_col.mpr h

lemma rows_mem {a : n → Matrix Unit m X.Fn} (h : ∀ i, a i ∈ V.hom (free X Unit)) :
    Mat.rows a ∈ V.hom (free X n) := mem_to_free_iff_row.mpr h

lemma mem_from_twist_free (L : Line X) :
    f ∈ ((free X m).twist L).hom W ↔ ∀ j, Mat.col f j ∈ L.bundle.hom W := by
  rw [L.hom_bundle_left, twist_left, mem_from_free_iff_col]

lemma mem_to_twist_free (L : Line X) :
    f ∈ V.hom ((free X n).twist L) ↔ ∀ i, Mat.row f i ∈ V.hom L.bundle := by
  have h {k : Type} [Fintype k] [DecidableEq k] :
      V.hom ((free X k).twist L) = (V.twist (-L)).hom (free X k) := by
    rw [twist_left, neg_neg]
  rw [← L.free_twist, h, h, mem_to_free_iff_row]

lemma mem_twist_free (L : Line X) :
    f ∈ (free X m).hom ((free X n).twist L) ↔ ∀ i j, f i j ∈ L.sects := by
  rw [mem_to_twist_free]
  refine forall_congr' fun i => ?_
  rw [mem_from_free_iff_col]
  exact forall_congr' fun _ => L.mem_bundle_sects

variable (V W)

def colEquiv (m : Type) [Fintype m] [DecidableEq m] :
    (free X m).hom W ≃ₗ[X.Reg] (m → W.sects) where
  toFun a j := ⟨_,mem_from_free_iff_col.mp a.property j⟩
  invFun b := ⟨_,cols_mem (fun j => (b j).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def biprod : Bundle X (m ⊕ n) :=
  mkFast (fun t => Mat.block (V.act t) (W.act t))
    (fun t => Mat.block_unit (V.unit t) (W.unit t))
    (fun _ _ _ => by dsimp only; rw [V.proj, W.proj, Mat.block_one])
    (fun _ _ _ => by dsimp only; rw [V.comp, W.comp, Grid.mat_block, Mat.block_mul])

lemma biprod_act {S} (t : X.Test S) :
    (V.biprod W).act t = Mat.block (V.act t) (W.act t) := rfl

lemma pull_biprod (u : Y ⟶ X) :
    (V.biprod W).pull u = (V.pull u).biprod (W.pull u) := rfl

lemma base_biprod (φ : A →+* B) :
    (V.biprod W).base φ = (V.base φ).biprod (W.base φ) := rfl

lemma biprod_free : (free X m).biprod (free X n) = free X (m ⊕ n) :=
  ext fun _ => Mat.block_one

lemma twist_biprod (L : Line X) :
    (V.biprod W).twist L = (V.twist L).biprod (W.twist L) :=
  ext fun _ => Mat.block_smul ..

variable {V W} {P : Bundle X p} {Q : Bundle X q}

lemma block_mem {g : Matrix q p X.Fn} (hf : f ∈ V.hom W) (hg : g ∈ P.hom Q) :
    Mat.block f g ∈ (V.biprod P).hom (W.biprod Q) := by
  intro S t
  rw [Mat.block_map, Mat.block_map, biprod_act, biprod_act, Mat.block_mul, Mat.block_mul,
    hf t, hg t]

lemma mem_fromRows {g : Matrix p m X.Fn} :
    f.fromRows g ∈ V.hom (W.biprod P) ↔ f ∈ V.hom W ∧ g ∈ V.hom P := by
  simp only [mem_hom, Matrix.fromRows_map, Matrix.fromRows_mul, biprod_act,
    Mat.block_mul_fromRows, Matrix.fromRows_ext_iff, forall_and]

lemma mem_fromCols {g : Matrix n p X.Fn} :
    f.fromCols g ∈ (V.biprod P).hom W ↔ f ∈ V.hom W ∧ g ∈ P.hom W := by
  simp only [mem_hom, Matrix.fromCols_map, Matrix.mul_fromCols, biprod_act,
    Mat.fromCols_mul_block, Matrix.fromCols_ext_iff, forall_and]

lemma fromRows_mem {g : Matrix p m X.Fn} (hf : f ∈ V.hom W) (hg : g ∈ V.hom P) :
    f.fromRows g ∈ V.hom (W.biprod P) := mem_fromRows.mpr ⟨hf,hg⟩

lemma fromCols_mem {g : Matrix n p X.Fn} (hf : f ∈ V.hom W) (hg : g ∈ P.hom W) :
    f.fromCols g ∈ (V.biprod P).hom W := mem_fromCols.mpr ⟨hf,hg⟩

lemma mem_biprod_right {a : Matrix (n ⊕ p) m X.Fn} :
    a ∈ V.hom (W.biprod P) ↔ a.toRows₁ ∈ V.hom W ∧ a.toRows₂ ∈ V.hom P := by
  rw [← mem_fromRows, Matrix.fromRows_toRows]

lemma mem_biprod_left {a : Matrix n (m ⊕ p) X.Fn} :
    a ∈ (V.biprod P).hom W ↔ a.toCols₁ ∈ V.hom W ∧ a.toCols₂ ∈ P.hom W := by
  rw [← mem_fromCols, Matrix.fromCols_toCols]

lemma Frame.biprod {a : Matrix m m X.Fn} {b : Matrix n n X.Fn}
    (ha : V.Frame a) (hb : W.Frame b) : (V.biprod W).Frame (Mat.block a b) where
  mem := by simpa only [biprod_free] using block_mem ha.mem hb.mem
  unit := Mat.block_unit ha.unit hb.unit

variable (V W)

lemma inl_mem : Matrix.fromRows 1 0 ∈ V.hom (V.biprod W) :=
  fromRows_mem (one_mem _) (Submodule.zero_mem _)

lemma inr_mem : Matrix.fromRows 0 1 ∈ W.hom (V.biprod W) :=
  fromRows_mem (Submodule.zero_mem _) (one_mem _)

lemma fst_mem : Matrix.fromCols 1 0 ∈ (V.biprod W).hom V :=
  fromCols_mem (one_mem _) (Submodule.zero_mem _)

lemma snd_mem : Matrix.fromCols 0 1 ∈ (V.biprod W).hom W :=
  fromCols_mem (Submodule.zero_mem _) (one_mem _)

variable (e : m ≃ p)

def reindex : Bundle X p :=
  mkFast (fun t => Matrix.reindex e e (V.act t))
    (fun t => Mat.reindex_unit e (V.unit t))
    (fun _ _ _ => by dsimp only; rw [V.proj, Matrix.reindex_apply, Matrix.submatrix_one_equiv])
    (fun _ _ _ => by
      simp only [Matrix.reindex_apply, V.comp, Grid.mat_submatrix, Matrix.submatrix_mul_equiv])

lemma reindex_act {S} (t : X.Test S) :
    (V.reindex e).act t = Matrix.reindex e e (V.act t) := rfl

lemma reindex_free : (free X m).reindex e = free X p :=
  ext fun _ => Matrix.submatrix_one_equiv _

lemma reindex_twist (L : Line X) :
    (V.twist L).reindex e = (V.reindex e).twist L := rfl

lemma pull_reindex (u : Y ⟶ X) :
    (V.reindex e).pull u = (V.pull u).reindex e := rfl

lemma base_reindex (φ : A →+* B) :
    (V.reindex e).base φ = (V.base φ).reindex e := rfl

lemma reindex_refl : V.reindex (Equiv.refl m) = V := rfl

lemma perm_mem : Mat.perm X.Fn e ∈ V.hom (V.reindex e) := by
  intro S t
  rw [Mat.perm_map, Mat.perm_map, Mat.perm_mul, Mat.mul_perm, reindex_act]
  ext i j
  change _ = V.act t (e.symm i) (e.symm (e j))
  rw [Equiv.symm_apply_apply]
  rfl

lemma perm_symm_mem : Mat.perm X.Fn e.symm ∈ (V.reindex e).hom V :=
  inv_mem (perm_mem V e) (Mat.perm_symm_mul e) (Mat.perm_mul_symm e)

variable {V W} {e}

lemma reindex_mem (d : n ≃ q) (e : m ≃ p) (hf : f ∈ V.hom W) :
    Matrix.reindex d e f ∈ (V.reindex e).hom (W.reindex d) := by
  intro S t
  change (f.map t.tgt).submatrix d.symm e.symm * (V.act t).submatrix e.symm e.symm =
    (W.act t).submatrix d.symm d.symm * (f.map t.src).submatrix d.symm e.symm
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hf t]

lemma Frame.reindex {a : Matrix m m X.Fn} (ha : V.Frame a) (e : m ≃ p) :
    (V.reindex e).Frame (Matrix.reindex e e a) where
  mem := by simpa only [reindex_free] using reindex_mem e e ha.mem
  unit := Mat.reindex_unit e ha.unit

end Bundle

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/AG/Sigma.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

open Space

variable {ι n p : Type} {m l : ι → Type}

open Matrix (blockDiagonal')

namespace Mat

variable {R S : Type*}

def srow (f : Matrix (Σ i, m i) n R) (i) : Matrix (m i) n R :=
  Matrix.of fun a b => f ⟨i,a⟩ b

def scol (f : Matrix n (Σ i, m i) R) (i) : Matrix n (m i) R :=
  Matrix.of fun a b => f a ⟨i,b⟩

def srows (f : ∀ i, Matrix (m i) n R) : Matrix (Σ i, m i) n R :=
  Matrix.of fun a => f a.1 a.2

def scols (f : ∀ i, Matrix n (m i) R) : Matrix n (Σ i, m i) R :=
  Matrix.of fun a b => f b.1 a b.2

section

variable (f : Matrix (Σ i, m i) n R) (g : Matrix n (Σ i, m i) R)

variable (u : ∀ i, Matrix (m i) n R) (v : ∀ i, Matrix n (m i) R)

@[simp] lemma srow_apply (i a b) : srow f i a b = f ⟨i,a⟩ b := rfl

@[simp] lemma scol_apply (i a b) : scol g i a b = g a ⟨i,b⟩ := rfl

@[simp] lemma srows_apply (a b) : srows u a b = u a.1 a.2 b := rfl

@[simp] lemma scols_apply (a b) : scols v a b = v b.1 a b.2 := rfl

@[simp] lemma srows_srow : srows (srow f) = f := rfl

@[simp] lemma scols_scol : scols (scol g) = g := rfl

@[simp] lemma srow_srows : srow (srows u) = u := rfl

@[simp] lemma scol_scols : scol (scols v) = v := rfl

lemma srow_map (φ : R → S) (i) : srow (f.map φ) i = (srow f i).map φ := rfl

lemma scol_map (φ : R → S) (i) : scol (g.map φ) i = (scol g i).map φ := rfl

lemma srow_ext_iff (f') : f=f' ↔ ∀ i, srow f i = srow f' i :=
  ⟨by rintro rfl; exact fun _ => rfl, fun h => congrArg srows (funext h)⟩

lemma scol_ext_iff (g') : g=g' ↔ ∀ i, scol g i = scol g' i :=
  ⟨by rintro rfl; exact fun _ => rfl, fun h => congrArg scols (funext h)⟩

variable [CommRing R] [Fintype n]

lemma srow_mul (x : Matrix n p R) (i) : srow (f*x) i = srow f i * x := rfl

lemma scol_mul (x : Matrix p n R) (i) : scol (x*g) i = x * scol g i := rfl

lemma srows_mul (x : Matrix n p R) : srows u * x = srows (fun i => u i * x) := rfl

lemma mul_scols (x : Matrix p n R) : x * scols v = scols (fun i => x * v i) := rfl

end

variable [CommRing R] [Fintype ι] [∀ i, Fintype (m i)]

lemma sum_scol_mul_srow (f : Matrix n (Σ i, m i) R) (g : Matrix (Σ i, m i) p R) :
    ∑ i, scol f i * srow g i = f*g := by
  ext
  simp [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sigma]

lemma scols_mul_srows (f : ∀ i, Matrix n (m i) R) (g : ∀ i, Matrix (m i) p R) :
    scols f * srows g = ∑ i, f i * g i :=
  (sum_scol_mul_srow (scols f) (srows g)).symm

variable [DecidableEq ι]

lemma srow_block_mul (a : ∀ i, Matrix (l i) (m i) R) (b : Matrix (Σ i, m i) n R) (i) :
    srow (blockDiagonal' a * b) i = a i * srow b i := by
  ext x y
  rw [srow_apply, Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp only [Matrix.mul_apply, Matrix.blockDiagonal'_apply_eq, srow_apply]
  · intro j _ h
    simp [Matrix.blockDiagonal'_apply_ne _ _ _ h.symm]
  · simp

lemma scol_mul_block (a : Matrix n (Σ i, m i) R) (b : ∀ i, Matrix (m i) (l i) R) (i) :
    scol (a * blockDiagonal' b) i = scol a i * b i := by
  ext x y
  rw [scol_apply, Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp only [Matrix.mul_apply, Matrix.blockDiagonal'_apply_eq, scol_apply]
  · intro j _ h
    simp [Matrix.blockDiagonal'_apply_ne _ _ _ h]
  · simp

lemma blockDiagonal_unit [∀ i, DecidableEq (m i)]
    (a : ∀ i, Matrix (m i) (m i) R) (ha : ∀ i, IsUnit (a i)) :
    IsUnit (blockDiagonal' a) := by
  refine SplitMono.unit ⟨blockDiagonal' (fun i => (a i)⁻¹), ?_⟩
  rw [← Matrix.blockDiagonal'_mul]
  simp_rw [inv_mul (ha _)]
  exact Matrix.blockDiagonal'_one

end Mat

lemma Grid.mat_blockDiagonal {κ : Type} {R : κ → LR A} {S : LR A}
    (g : Grid R S) [DecidableEq ι] (a : ∀ j i, Matrix (l i) (m i) (R j)) :
    g.mat (fun j => blockDiagonal' (a j)) =
      blockDiagonal' (fun i => g.mat (fun j => a j i)) := by
  ext ⟨i,x⟩ ⟨i',y⟩
  by_cases h : i = i'
  · subst i'
    simp [Grid.mat_apply]
  · simp only [Grid.mat_apply, Matrix.blockDiagonal'_apply_ne _ _ _ h]
    exact map_zero g

variable [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

namespace Bundle

section

variable [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (V : ∀ i, Bundle X (m i))

def sigma : Bundle X (Σ i, m i) :=
  mkFast (fun t => blockDiagonal' (fun i => (V i).act t))
    (fun t => Mat.blockDiagonal_unit _ (fun i => (V i).unit t))
    (fun _ _ _ => by simp only [Bundle.proj]; exact Matrix.blockDiagonal'_one)
    (fun _ _ _ => by simp only [Bundle.comp, Grid.mat_blockDiagonal, Matrix.blockDiagonal'_mul])

lemma sigma_act {S} (t : X.Test S) :
    (sigma V).act t = blockDiagonal' (fun i => (V i).act t) := rfl

lemma pull_sigma (u : Y ⟶ X) :
    (sigma V).pull u = sigma (fun i => (V i).pull u) := rfl

lemma base_sigma (φ : A →+* B) :
    (sigma V).base φ = sigma (fun i => (V i).base φ) := rfl

lemma sigma_free : sigma (fun i => free X (m i)) = free X (Σ i, m i) :=
  ext fun _ => Matrix.blockDiagonal'_one

lemma twist_sigma (L : Line X) :
    (sigma V).twist L = sigma (fun i => (V i).twist L) :=
  ext fun t => (Matrix.blockDiagonal'_smul (L.act t).val (fun i => (V i).act t)).symm

variable {V} {W : Bundle X n}

lemma mem_sigma_left {f : Matrix n (Σ i, m i) X.Fn} :
    f ∈ (sigma V).hom W ↔ ∀ i, Mat.scol f i ∈ (V i).hom W := by
  simp only [mem_hom, sigma_act]
  conv_lhs =>
    enter [S,t]
    rw [Mat.scol_ext_iff]
    enter [i]
    rw [Mat.scol_mul_block, Mat.scol_mul, Mat.scol_map, Mat.scol_map]
  exact ⟨fun h i _ t => h t i, fun h _ t i => h i t⟩

lemma mem_sigma_right {f : Matrix (Σ i, m i) n X.Fn} :
    f ∈ W.hom (sigma V) ↔ ∀ i, Mat.srow f i ∈ W.hom (V i) := by
  simp only [mem_hom, sigma_act]
  conv_lhs =>
    enter [S,t]
    rw [Mat.srow_ext_iff]
    enter [i]
    rw [Mat.srow_block_mul, Mat.srow_mul, Mat.srow_map, Mat.srow_map]
  exact ⟨fun h i _ t => h t i, fun h _ t i => h i t⟩

lemma scols_mem {f : ∀ i, Matrix n (m i) X.Fn} (hf : ∀ i, f i ∈ (V i).hom W) :
    Mat.scols f ∈ (sigma V).hom W := mem_sigma_left.mpr hf

lemma srows_mem {f : ∀ i, Matrix (m i) n X.Fn} (hf : ∀ i, f i ∈ W.hom (V i)) :
    Mat.srows f ∈ W.hom (sigma V) := mem_sigma_right.mpr hf

lemma scol_one_mem (V : ∀ i, Bundle X (m i)) (i) :
    Mat.scol 1 i ∈ (V i).hom (sigma V) := mem_sigma_left.mp (one_mem _) i

lemma srow_one_mem (V : ∀ i, Bundle X (m i)) (i) :
    Mat.srow 1 i ∈ (sigma V).hom (V i) := mem_sigma_right.mp (one_mem _) i

lemma blockDiagonal_mem [∀ i, Fintype (l i)] [∀ i, DecidableEq (l i)]
    {U : ∀ i, Bundle X (l i)} {f : ∀ i, Matrix (l i) (m i) X.Fn}
    (hf : ∀ i, f i ∈ (V i).hom (U i)) :
    blockDiagonal' f ∈ (sigma V).hom (sigma U) := by
  intro S t
  rw [Matrix.blockDiagonal'_map _ _ (map_zero t.tgt),
    Matrix.blockDiagonal'_map _ _ (map_zero t.src),
    sigma_act, sigma_act, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  simp_rw [hf _ t]

lemma Frame.sigma {e : ∀ i, Matrix (m i) (m i) X.Fn} (h : ∀ i, (V i).Frame (e i)) :
    (sigma V).Frame (blockDiagonal' e) where
  mem := by simpa only [sigma_free] using blockDiagonal_mem (fun i => (h i).mem)
  unit := Mat.blockDiagonal_unit _ (fun i => (h i).unit)

variable (V W)

def sigmaLeftEquiv : (sigma V).hom W ≃ₗ[X.Reg] (∀ i, (V i).hom W) where
  toFun f i := ⟨_, mem_sigma_left.mp f.property i⟩
  invFun f := ⟨_, scols_mem (fun i => (f i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sigmaRightEquiv : W.hom (sigma V) ≃ₗ[X.Reg] (∀ i, W.hom (V i)) where
  toFun f i := ⟨_, mem_sigma_right.mp f.property i⟩
  invFun f := ⟨_, srows_mem (fun i => (f i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end

section

variable [Fintype p] [DecidableEq p] {V : Bundle X ι} {W : Bundle X n}

lemma mem_reindex_left (e : ι ≃ p) {f : Matrix n p X.Fn} :
    f ∈ (V.reindex e).hom W ↔ f.submatrix id e ∈ V.hom W := by
  rw [← Mat.mul_perm]
  refine ⟨fun h => mul_mem h (perm_mem V e), fun h => ?_⟩
  simpa only [Matrix.mul_assoc,Mat.perm_mul_symm, Matrix.mul_one]
    using mul_mem h (perm_symm_mem V e)

lemma mem_reindex_right (e : n ≃ p) {f : Matrix p ι X.Fn} :
    f ∈ V.hom (W.reindex e) ↔ f.submatrix e id ∈ V.hom W := by
  rw [show f.submatrix e id = _ from (Mat.perm_mul e.symm f).symm]
  refine ⟨fun h => mul_mem (perm_symm_mem W e) h, fun h => ?_⟩
  simpa only [← Matrix.mul_assoc,Mat.perm_mul_symm,Matrix.one_mul]
    using mul_mem (perm_mem W e) h

end

variable (L : ι → Line X)

def lines : Bundle X ι :=
  (sigma (fun i => (L i).bundle)).reindex (Equiv.sigmaPUnit ι)

lemma lines_act {S} (t : X.Test S) :
    (lines L).act t = Matrix.diagonal (fun i => ((L i).act t).val) := by
  ext i j
  change blockDiagonal' (fun i => (L i).bundle.act t) ⟨i,()⟩ ⟨j,()⟩ = _
  rw [Matrix.diagonal_apply]
  split
  · subst j; rw [Matrix.blockDiagonal'_apply_eq]; rfl
  · exact Matrix.blockDiagonal'_apply_ne _ _ _ ‹_›

lemma pull_lines (u : Y ⟶ X) :
    (lines L).pull u = lines (fun i => (L i).pull u) := rfl

lemma base_lines (φ : A →+* B) :
    (lines L).base φ = lines (fun i => (L i).base φ) := rfl

lemma lines_zero : lines (fun _ : ι => (0 : Line X)) = free X ι := by
  simp only [lines, Line.bundle_zero, sigma_free, reindex_free]

lemma twist_lines (M : Line X) : (lines L).twist M = lines (fun i => M + L i) := by
  rw [lines, lines, ← reindex_twist, twist_sigma]
  rfl

lemma lines_const (M : Line X) : lines (fun _ : ι => M) = (free X ι).twist M := by
  rw [← lines_zero, twist_lines, add_zero]

variable {L} {W : Bundle X n}

lemma mem_lines_left {f : Matrix n ι X.Fn} :
    f ∈ (lines L).hom W ↔ ∀ i, Mat.col f i ∈ (L i).bundle.hom W := by
  rw [lines, mem_reindex_left, mem_sigma_left]
  rfl

lemma mem_lines_right {f : Matrix ι n X.Fn} :
    f ∈ W.hom (lines L) ↔ ∀ i, Mat.row f i ∈ W.hom (L i).bundle := by
  rw [lines, mem_reindex_right, mem_sigma_right]
  rfl

lemma mem_lines_lines {M : n → Line X} {f : Matrix n ι X.Fn} :
    f ∈ (lines L).hom (lines M) ↔ ∀ i j, f i j ∈ (M i - L j).sects := by
  simp only [mem_lines_right, mem_lines_left, Line.mem_bundle_hom, Mat.col_apply, Mat.row_apply]

lemma diagonal_lines_mem {M : ι → Line X} {f : ι → X.Fn}
    (hf : ∀ i, f i ∈ (M i - L i).sects) :
    Matrix.diagonal f ∈ (lines L).hom (lines M) := by
  rw [mem_lines_lines]
  intro i j
  rw [Matrix.diagonal_apply]
  split
  · subst j; exact hf i
  · exact Submodule.zero_mem _

lemma mem_free_lines {f : Matrix ι n X.Fn} :
    f ∈ (free X n).hom (lines L) ↔ ∀ i j, f i j ∈ (L i).sects := by
  simp only [← lines_zero, mem_lines_lines, sub_zero]

lemma mem_sects_lines {f : Matrix ι Unit X.Fn} :
    f ∈ (lines L).sects ↔ ∀ i, f i () ∈ (L i).sects := by
  rw [sects, mem_free_lines]
  exact ⟨fun h i => h i (), fun h i _ => h i⟩

variable (L)

def sectsLinesEquiv : (lines L).sects ≃ₗ[X.Reg] (∀ i, (L i).sects) where
  toFun s i := ⟨_,mem_sects_lines.mp s.property i⟩
  invFun s := ⟨Matrix.of (fun i _ => (s i).val), mem_sects_lines.mpr fun i => (s i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Bundle

end Conjectures.Bsd.SeedEcTower.AG

end

end

end
