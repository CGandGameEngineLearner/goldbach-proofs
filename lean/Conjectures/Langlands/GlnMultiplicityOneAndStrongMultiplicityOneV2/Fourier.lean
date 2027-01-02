import Conjectures.Langlands.GlnMultiplicityOneAndStrongMultiplicityOneV2.Dual

namespace GlobalGL
noncomputable section
open Matrix hiding mul_inv_rev inv_inj
open AdelicHN
variable {A F : Type} [CommRing A] [Field F] {O : Subring A} {δ : F →+* A} {n : ℕ}
abbrev Gr (A : Type) [CommRing A] (n : ℕ) := GeneralLinearGroup (Fin n) A
abbrev Rat (δ : F →+* A) (n : ℕ) : Subgroup (Gr A n) := (GeneralLinearGroup.map δ).range
abbrev MatA (A : Type) (n : ℕ) := Matrix (Fin n) (Fin n) A

theorem tube_mul {d : Aˣ} {x y : A} (hx : x ∈ O) (hy : y ∈ Tube O d) : x*y ∈ Tube O d := by
  change d.inv*(x*y) ∈ O
  rw [mul_left_comm]
  exact O.mul_mem hx hy

theorem tube_one {x : A} : x ∈ Tube O 1 ↔ x ∈ O := by
  change (1 : A)*x ∈ O ↔ _
  rw [one_mul]

def Deep (O : Subring A) (d : Aˣ) (m : MatA A n) := ∀ i j, m i j ∈ Tube O d
variable {d : Aˣ} {m l : MatA A n}

theorem Deep.mul (h : Deep O d m) (h' : clean O l) : Deep O d (l*m) := by
  intro i j
  rw [Matrix.mul_apply]
  exact (Tube O d).sum_mem fun k _ => tube_mul (h' i k) (h k j)

theorem Deep.right (h : Deep O d m) (h' : clean O l) : Deep O d (m*l) := by
  intro i j
  rw [Matrix.mul_apply]
  exact (Tube O d).sum_mem fun k _ => by rw [mul_comm];exact tube_mul (h' k j) (h i k)

theorem Deep.toClean (h : Deep O d m) (hd : d.val ∈ O) : clean O m := by
  intro i j
  obtain ⟨x,hx,e⟩ := tub.mp (h i j)
  rw [e];exact O.mul_mem hd hx

theorem Deep.shrink {e : Aˣ} (h : Deep O d m) (le : Tube O d ≤ Tube O e) : Deep O e m :=
  fun i j => le (h i j)

def level (O : Subring A) (n : ℕ) (d : Aˣ) : Subgroup (Gr A n) where
  carrier := {g | g ∈ compactGroup O n ∧ Deep O d (g.val-1)}
  one_mem' := ⟨(compactGroup O n).one_mem, by intro i j;simp⟩
  mul_mem' := by
    rintro g h ⟨hg,hg'⟩ ⟨hh,hh'⟩
    refine ⟨(compactGroup O n).mul_mem hg hh,?_⟩
    rw [Units.val_mul,show g.val*h.val-1 = g.val*(h.val-1)+(g.val-1) by
      rw [mul_sub,Matrix.mul_one,sub_add_sub_cancel]]
    exact fun i j => (Tube O d).add_mem ((hh'.mul ((mem_compact _ _).mp hg).1) i j) (hg' i j)
  inv_mem' := by
    rintro g ⟨hg,h⟩
    refine ⟨(compactGroup O n).inv_mem hg,?_⟩
    have h' := h.mul ((mem_compact _ _).mp hg).2
    rw [mul_sub,Matrix.mul_one,Units.inv_val] at h'
    change Deep O d (g.inv-1)
    rw [← neg_sub]
    exact fun i j => (Tube O d).neg_mem (h' i j)

theorem level_normal (b : Gr A n) (hb : b ∈ compactGroup O n)
    {x : Gr A n} (hx : x ∈ level O n d) : b*x*b⁻¹ ∈ level O n d := by
  obtain ⟨h,h'⟩ := (mem_compact _ _).mp hb
  refine ⟨(compactGroup O n).mul_mem ((compactGroup O n).mul_mem hb hx.1)
    ((compactGroup O n).inv_mem hb),?_⟩
  have e := (hx.2.mul h).right h'
  rw [mul_sub,Matrix.mul_one,sub_mul,Units.val_inv] at e
  exact e

theorem level_mono {e : Aˣ} (le : Tube O d ≤ Tube O e) : level O n d ≤ level O n e :=
  fun _ h => ⟨h.1,h.2.shrink le⟩

theorem level_code (hc : finiteCoding O) (d : Aˣ) (n : ℕ) :
    ∃ (T : Type) (_ : Finite T) (c : Gr A n → T), ∀ x ∈ compactGroup O n,
    ∀ y ∈ compactGroup O n, c x = c y → x⁻¹*y ∈ level O n d := by
  obtain ⟨T,ht,f,hf⟩ := hc d.inv
  refine ⟨Fin n → Fin n → T,inferInstance,fun g i j => f (g.val i j),fun x hx y hy e => ?_⟩
  have h : Deep O d (y.val-x.val) := fun i j =>
    hf _ _ (((mem_compact _ _).mp hy).1 i j) (((mem_compact _ _).mp hx).1 i j) (congrFun (congrFun e.symm i) j)
  have hh := h.mul ((mem_compact _ _).mp hx).2
  rw [mul_sub,Units.inv_val] at hh
  exact ⟨(compactGroup O n).mul_mem ((compactGroup O n).inv_mem hx) hy,hh⟩

theorem Lattice.integral (L : Lattice O δ) (d : Aˣ) :
    ∃ e : Aˣ, e.val ∈ O ∧ Tube O e ≤ Tube O d := by
  obtain ⟨e,he,h⟩ := L.meet 1 d
  exact ⟨e,tube_one.mp (he (tub.mpr ⟨_,O.one_mem,(mul_one _).symm⟩)),h⟩

theorem Lattice.conjugate (L : Lattice O δ) (g : Gr A n) (d : Aˣ) :
    ∃ e : Aˣ, ∀ x ∈ level O n e, g⁻¹*x*g ∈ level O n d := by
  obtain ⟨c,hc,h⟩ := L.clear_many (fun z : Bool × Fin n × Fin n =>
    if z.1 then g.val z.2.1 z.2.2 else g.inv z.2.1 z.2.2)
  have h1 : clean O (c.val • g.val) := fun i j => h (true,i,j)
  have h2 : clean O (c.val • g.inv) := fun i j => h (false,i,j)
  obtain ⟨b,hb,he⟩ := L.integral d
  let e := c*c*b
  have h' (m : MatA A n) (hm : Deep O e m) :
      Deep O b (g.inv*m*g.val) := by
    choose y hy eq using fun i j => tub.mp (hm i j)
    let Y : MatA A n := of y
    have e' : m = e.val • Y := by ext i j;exact eq i j
    have hz : Deep O b (b.val • Y) := fun i j => tin b (hy i j)
    rw [show g.inv*m*g.val = (c.val • g.inv) * (b.val • Y) * (c.val • g.val) by
      rw [e']; simp only [e,Units.val_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
      rw [mul_comm b.val c.val,mul_assoc]]
    exact (hz.mul h2).right h1
  refine ⟨e,fun x hx => ?_⟩
  have h3 := h' _ hx.2
  have h4 := h' _ ((show x⁻¹ ∈ level O n e from (level O n e).inv_mem hx).2)
  rw [mul_sub,Matrix.mul_one,sub_mul,g.inv_val] at h3 h4
  refine ⟨(mem_compact _ _).mpr ⟨?_,?_⟩,h3.shrink he⟩
  · have hc' := h3.toClean hb
    change clean O (g.inv*x.val*g.val)
    exact fun i j => by
      have e := O.add_mem (hc' i j) (clean_one O i j)
      rwa [← Matrix.add_apply,sub_add_cancel] at e
  · have hc' := h4.toClean hb
    change clean O (g.inv*(x.inv*g.val))
    rw [← mul_assoc]
    exact fun i j => by
      have e := O.add_mem (hc' i j) (clean_one O i j)
      rwa [← Matrix.add_apply,sub_add_cancel] at e

def Fixed (O : Subring A) (f : Gr A n → ℂ) : Prop :=
  ∃ d, ∀ g, ∀ a ∈ level O n d, f (g*a) = f g

theorem Fixed.translate {f : Gr A n → ℂ} (hf : Fixed O f) (L : Lattice O δ)
    (g : Gr A n) : Fixed O (right g f) := by
  obtain ⟨d,h⟩ := hf
  obtain ⟨e,he⟩ := L.conjugate g d
  exact ⟨e,fun x a ha => by unfold right;rw [show x*a*g = (x*g)*(g⁻¹*a*g) by group,h _ _ (he a ha)]⟩

theorem Fixed.sub {f g : Gr A n → ℂ} (hf : Fixed O f) (hg : Fixed O g)
    (L : Lattice O δ) : Fixed O (f-g) := by
  obtain ⟨d,h⟩ := hf
  obtain ⟨e,h'⟩ := hg
  obtain ⟨a,h1,h2⟩ := L.meet d e
  exact ⟨a,fun x b hb => by simp only [Pi.sub_apply,h x b (level_mono h1 hb),h' x b (level_mono h2 hb)]⟩

end
end GlobalGL

namespace GlobalGL
noncomputable section
open Finset
variable {G : Type} [Group G] {H B C Γ : Subgroup G}

def Cos (Γ C : Subgroup G) (x y : G) : Prop := ∃ a ∈ Γ, ∃ b ∈ C, x = a*y*b

theorem Cos.refl (x : G) : Cos Γ C x x :=
  ⟨1,Γ.one_mem,1,C.one_mem,by group⟩

theorem Cos.symm {x y : G} (h : Cos Γ C x y) : Cos Γ C y x := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  exact ⟨a⁻¹,Γ.inv_mem ha,b⁻¹,C.inv_mem hb,by group⟩

theorem Cos.trans {x y z : G} (h : Cos Γ C x y) (k : Cos Γ C y z) : Cos Γ C x z := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  obtain ⟨c,hc,d,hd,rfl⟩ := k
  exact ⟨a*c,Γ.mul_mem ha hc,d*b,C.mul_mem hd hb,by group⟩

theorem Cos.right {x y u : G} (h : Cos Γ C x y) (hn : ∀ c ∈ C, u⁻¹*c*u ∈ C) :
    Cos Γ C (x*u) (y*u) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  exact ⟨a,ha,_,hn _ hb,by group⟩

structure Samples (H Γ C : Subgroup G) where
  s : Finset G
  good : ∀ x ∈ s, x ∈ H
  rep : ∀ x ∈ H, ∃! y, y ∈ s ∧ Cos Γ C x y

structure Window (H Γ B C : Subgroup G) : Prop where
  incl : B ≤ H
  cover : ∀ x ∈ H, ∃ a ∈ Γ, ∃ y ∈ B, x = a*y
  normal : ∀ u ∈ B, ∀ c ∈ C, u⁻¹*c*u ∈ C
  codes : ∃ (T : Type) (_ : Finite T) (p : G → T),
    ∀ x ∈ B, ∀ y ∈ B, p x = p y → x⁻¹*y ∈ C

theorem Window.samples (h : Window H Γ B C) : Nonempty (Samples H Γ C) := by
  classical
  let E : Setoid B := ⟨fun x y => Cos Γ C x.val y.val,
    ⟨fun _ => Cos.refl _,fun t => t.symm,fun t u => t.trans u⟩⟩
  let X := Quotient E
  let s := fun i : X => i.out.val
  have hx (i : X) : Quotient.mk E i.out = i := Quotient.out_eq i
  have he (i j : X) (e : Cos Γ C (s i) (s j)) : i = j :=
    (hx i).symm.trans ((show Quotient.mk E i.out = Quotient.mk E j.out from Quotient.sound e).trans (hx j))
  obtain ⟨T,hT,p,hp⟩ := h.codes
  have hx' : Finite X := by
    apply Finite.of_injective (fun i => p (s i))
    intro i j e
    exact he i j ⟨1,Γ.one_mem,_,hp (s j) j.out.property (s i) i.out.property e.symm,by group⟩
  let _ := Fintype.ofFinite X
  refine ⟨⟨univ.image s,?_,?_⟩⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h.incl i.out.property
  intro x hx'
  obtain ⟨a,ha,y,hy,rfl⟩ := h.cover x hx'
  let i := Quotient.mk E (⟨y,hy⟩ : B)
  have hq : Cos Γ C y (s i) := Quotient.exact (show i = Quotient.mk E i.out from (hx i).symm)
  have hy' := (show Cos Γ C (a*y) y from ⟨a,ha,_,C.one_mem,by group⟩).trans hq
  refine ⟨s i,⟨mem_image_of_mem _ (mem_univ _),hy'⟩,fun z hz => ?_⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz.1
  exact congrArg s (he j i (hz.2.symm.trans hy'))

theorem Window.transitive (h : Window H Γ B C) (x y : G) (hx : x ∈ H) (hy : y ∈ H) :
    ∃ u ∈ B, ∀ g, Cos Γ C (g*u) y ↔ Cos Γ C g x := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h.cover x hx
  obtain ⟨d,hd,e,he,rfl⟩ := h.cover y hy
  let u := b⁻¹*e
  have hu := B.mul_mem (B.inv_mem hb) he
  have q : Cos Γ C (a*b*u) (d*e) :=
    ⟨a*d⁻¹,Γ.mul_mem ha (Γ.inv_mem hd),1,C.one_mem,by unfold u;group⟩
  refine ⟨u,hu,fun g => ⟨fun t => ?_,fun t => (t.right (h.normal _ hu)).trans q⟩⟩
  simpa only [u,mul_inv_cancel_right] using (t.trans q.symm).right (h.normal _ (B.inv_mem hu))

theorem Window.integral (h : Window H Γ B C) (S : Samples H Γ C)
    (μ : Mean G (· ∈ H)) (f : G → ℂ)
    (hf : ∀ x ∈ H, ∀ y ∈ H, Cos Γ C x y → f x = f y) :
    μ.ev f = (S.s.card : ℂ)⁻¹ * ∑ x ∈ S.s, f x := by
  classical
  let I := fun x g => if Cos Γ C g x then (1 : ℂ) else 0
  have hI (x y) (hx : x ∈ H) (hy : y ∈ H) : μ.ev (I x) = μ.ev (I y) := by
    obtain ⟨u,hu,ht⟩ := h.transitive x y hx hy
    rw [← μ.right (I y) u (h.incl hu)]
    exact congrArg _ (funext fun g => by simp only [I,ht])
  have formula (v : G → ℂ) (hv : ∀ x ∈ H, ∀ y ∈ H, Cos Γ C x y → v x = v y) :
      μ.ev v = (∑ x ∈ S.s, v x) * μ.ev (I 1) := by
    rw [← show μ.ev (∑ x ∈ S.s, v x • I x) = (∑ x ∈ S.s, v x) * μ.ev (I 1) by
      rw [map_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun x hx => by
        rw [map_smul,hI x 1 (S.good x hx) H.one_mem,smul_eq_mul]]
    apply μ.supp
    intro g hg
    obtain ⟨x,⟨hx,hgx⟩,huniq⟩ := S.rep _ hg
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem x hx]
    · simp [I,hgx,hv g hg x (S.good x hx) hgx]
    intro y hy ne
    have hne : ¬Cos Γ C g y := fun he => ne (huniq _ ⟨hy,he⟩)
    simp [I,hne]
  have one := formula (fun _ => 1) (fun _ _ _ _ _ => rfl)
  rw [μ.norm,Finset.sum_const,nsmul_eq_mul,mul_one] at one
  rw [formula f hf,← inv_eq_of_mul_eq_one_right one.symm,mul_comm]

theorem Window.unique (h : Window H Γ B C)
    (μ ν : Mean G (· ∈ H)) (f : G → ℂ)
    (hf : ∀ x ∈ H, ∀ y ∈ H, Cos Γ C x y → f x = f y) :
    μ.ev f = ν.ev f := by
  obtain ⟨S⟩ := h.samples
  rw [h.integral S μ f hf,h.integral S ν f hf]

end
end GlobalGL

namespace GlobalGL
noncomputable section
open Matrix hiding mul_inv_rev inv_inj
open AdelicHN Finset
variable {A F : Type} [CommRing A] [Field F] {O : Subring A} {δ : F →+* A}
  {n r : ℕ} {u v : Gr A n}

def Upper (u : Gr A n) := (∀ i, u.val i i = 1) ∧ ∀ i j, j < i → u.val i j = 0

/- The elementary unitriangular lemmas in the verified Satake foundation,
generalized from a field to a commutative ring. -/
theorem upper_product (hu : Upper u) (hv : Upper v)
    (i j : Fin n) (h : j ≤ i) :
    (u * v).val i j = v.val i j := by
  rw [Units.val_mul, Matrix.mul_apply, sum_eq_single_of_mem i (mem_univ i)]
  · rw [hu.1, one_mul]
  intro k _ hki
  rcases hki.lt_or_gt with h'|h'
  · rw [hu.2 _ _ h', zero_mul]
  · rw [hv.2 _ _ (lt_of_le_of_lt h h'), mul_zero]

theorem upper_mul (hu : Upper u) (hv : Upper v) : Upper (u * v) :=
  ⟨fun i => (upper_product hu hv i i le_rfl).trans (hv.1 i),
   fun i j h => (upper_product hu hv i j h.le).trans (hv.2 _ _ h)⟩

theorem upper_one : Upper (1 : Gr A n) := by
  constructor
  · intro i
    simp
  · intro i j hij
    simp [hij.ne']

theorem upper_inv (hu : Upper u) : Upper u⁻¹ := by
  have aux (d : ℕ) (hd : d ≤ n) : ∀ i j : Fin n, d ≤ i.val → j ≤ i →
      u.inv i j = (1 : MatA A n) i j := by
    induction hd using Nat.decreasingInduction with
    | self => intro i j hi _; omega
    | of_succ d hd ih =>
      intro i j hi hj
      conv_rhs => rw [← Units.val_inv u, Matrix.mul_apply]
      rw [sum_eq_single_of_mem i (mem_univ i)]
      · rw [hu.1, one_mul]
      intro k _ hki
      rcases hki.lt_or_gt with h|h
      · rw [hu.2 _ _ h, zero_mul]
      · rw [ih k j (by omega) (by omega), Matrix.one_apply, ite_eq_right (by omega), mul_zero]
  constructor
  · intro i
    exact (aux 0 (Nat.zero_le _) i i (Nat.zero_le _) le_rfl).trans (Matrix.one_apply_eq _)
  · intro i j h
    exact (aux 0 (Nat.zero_le _) i j (Nat.zero_le _) h.le).trans (Matrix.one_apply_ne h.ne')

theorem upper_simple (hu : Upper u) (hv : Upper v)
    (i j : Fin n) (h : i.val + 1 = j.val) :
    (u * v).val i j = u.val i j + v.val i j := by
  rw [Units.val_mul, Matrix.mul_apply, ← sum_erase_add _ _ (mem_univ i)]
  have hji : j ≠ i := by omega
  rw [sum_eq_single_of_mem j (mem_erase.mpr ⟨hji, mem_univ _⟩), hu.1, hv.1, one_mul, mul_one]
  intro k hk hkj
  have hki := (mem_erase.mp hk).1
  rcases hki.lt_or_gt with h'|h'
  · rw [hu.2 _ _ h', zero_mul]
  · rw [hv.2 k j (by omega), mul_zero]


def UC (A : Type) [CommRing A] (n r : ℕ) : Subgroup (Gr A n) where
  carrier := {x | Upper x ∧ ∀ j : Fin n, j.val < r → ∀ i, x.val i j = (1 : MatA A n) i j}
  one_mem' := ⟨upper_one,fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro x y ⟨h,hx⟩ ⟨h',hy⟩
    refine ⟨upper_mul h h',fun j hj i => ?_⟩
    rw [Units.val_mul,Matrix.mul_apply]
    simp only [hy j hj,← Matrix.mul_apply,Matrix.mul_one,hx j hj]
  inv_mem' := by
    rintro x ⟨h,hx⟩
    refine ⟨upper_inv h,fun j hj i => ?_⟩
    conv_rhs => rw [← x.inv_val,Matrix.mul_apply]
    simp only [hx j hj,← Matrix.mul_apply,Matrix.mul_one]
    rfl

theorem UC.le {t : ℕ} (h : r ≤ t) : UC A n t ≤ UC A n r :=
  fun _ hx => ⟨hx.1,fun j hj => hx.2 j (lt_of_lt_of_le hj h)⟩

theorem UC.full : UC A n 0 = Subgroup.closure {u : Gr A n | Upper u} := by
  apply le_antisymm
  · exact fun x hx => Subgroup.subset_closure hx.1
  rw [Subgroup.closure_le]
  exact fun x hx => ⟨hx,fun j hj => (Nat.not_lt_zero _ hj).elim⟩

theorem UC.bot (h : n ≤ r) : UC A n r = ⊥ := by
  apply bot_unique
  intro x hx
  exact (show x = 1 from Units.ext (Matrix.ext fun i j => hx.2 j (lt_of_lt_of_le j.isLt h) i))

def pre (h : r < n) (i : Fin r) : Fin n := ⟨i.val,by omega⟩
def slot (h : r < n) : Fin n := ⟨r,h⟩
def colMat (h : r < n) (x : Fin r → A) : MatA A n :=
  of fun i j => if j.val = r then if hi : i.val < r then x ⟨i.val,hi⟩ else 0 else 0

theorem col_block (h : r < n) (x : Fin r → A) : Block r (colMat h x) := by
  intro i j hn
  simp only [colMat,of_apply]
  split_ifs <;> first | rfl | omega

def col (h : r < n) (x : Fin r → A) : Gr A n := trans (col_block h x)

theorem col_apply (h : r < n) (x : Fin r → A) (i j) :
    (col h x).val i j = (1 : MatA A n) i j + colMat h x i j := rfl

theorem col_uc (h : r < n) (x : Fin r → A) : col h x ∈ UC A n r := by
  refine ⟨⟨fun i => ?_,fun i j hij => ?_⟩,fun j hj i => ?_⟩
  · rw [col_apply,col_block h x _ _ (by omega),one_apply_eq,add_zero]
  · rw [col_apply,col_block h x _ _ (by omega),one_apply_ne hij.ne',add_zero]
  rw [col_apply,col_block h x _ _ (by omega),add_zero]

theorem col_add (h : r < n) (x y : Fin r → A) : col h (x+y) = col h x * col h y := by
  unfold col
  rw [trans_add]
  apply Units.ext
  change 1 + colMat h (x+y) = 1 + (colMat h x + colMat h y)
  congr 1
  ext i j
  simp only [colMat,of_apply,Matrix.add_apply,Pi.add_apply]
  split_ifs <;> simp

theorem col_zero (h : r < n) : col h (0 : Fin r → A) = 1 := by
  apply Units.ext
  ext i j
  simp [col_apply,colMat]

theorem col_inv (h : r < n) (x : Fin r → A) : (col h x)⁻¹ = col h (-x) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← col_add,add_neg_cancel,col_zero]

theorem cut (hu : u ∈ UC A n r) {j : Fin n} (hj : j.val ≤ r) (i) :
    (u*v).val i j = v.val i j + ∑ k ∈ univ.filter (fun k : Fin n => r ≤ k.val),
      (u.val i k - (1 : MatA A n) i k) * v.val k j := by
  have e : u.val*v.val = v.val+(u.val-1)*v.val := by
    rw [sub_mul,Matrix.one_mul,add_sub_cancel]
  rw [Units.val_mul,e,Matrix.add_apply,Matrix.mul_apply]
  congr 1
  symm
  apply sum_subset (filter_subset _ _)
  intro k _ hk
  have h : k.val < r := by simpa using hk
  rw [hu.2 k h i,sub_self,zero_mul]

theorem extract_add (h : r < n) (hu : u ∈ UC A n r) (hv : v ∈ UC A n r) (i : Fin r) :
    (u*v).val (pre h i) (slot h) = u.val (pre h i) (slot h) + v.val (pre h i) (slot h) := by
  rw [cut hu (j := slot h) (by unfold slot;simp),sum_eq_single_of_mem (slot h) (by simp [slot])]
  · rw [hv.1.1,one_apply_ne (show pre h i ≠ slot h by unfold pre slot;intro e;have := congrArg Fin.val e;simp at this;omega),
      sub_zero,mul_one,add_comm]
  intro k hk ne
  have hl : slot h < k := Fin.lt_def.mpr (lt_of_le_of_ne (mem_filter.mp hk).2
    (fun e => ne (Fin.ext e.symm)))
  rw [hv.1.2 _ _ hl,mul_zero]

theorem cut_next (h : r < n) (hu : u ∈ UC A n r)
    (hz : ∀ i, u.val (pre h i) (slot h) = 0) : u ∈ UC A n (r+1) := by
  refine ⟨hu.1,fun j hj i => ?_⟩
  by_cases he : j.val < r
  · exact hu.2 j he i
  have e : j = slot h := Fin.ext (show j.val = r by omega)
  subst j
  rcases lt_trichotomy i (slot h) with hl|rfl|hl
  · rw [one_apply_ne hl.ne]
    exact hz ⟨i.val,hl⟩
  · rw [hu.1.1,one_apply_eq]
  rw [one_apply_ne hl.ne',hu.1.2 _ _ hl]

theorem extract_col (h : r < n) (x : Fin r → A) (i : Fin r) :
    (col h x).val (pre h i) (slot h) = x i := by
  rw [col_apply,Matrix.one_apply,ite_eq_right (show pre h i ≠ slot h by
    intro e;have hh := congrArg Fin.val e;exact i.isLt.ne hh),zero_add]
  simp [colMat,slot,pre,i.isLt]

theorem col_split (h : r < n) (hu : u ∈ UC A n r) :
    ∃ z ∈ UC A n (r+1), ∃ x : Fin r → A, u = z * col h x := by
  let x := fun i => u.val (pre h i) (slot h)
  refine ⟨u*col h (-x),cut_next h ((UC A n r).mul_mem hu (col_uc _ _)) ?_,x,?_⟩
  · intro i
    rw [extract_add h hu (col_uc _ _),extract_col,Pi.neg_apply]
    exact add_neg_cancel _
  rw [← col_inv];group

theorem col_norm (h : r < n) (hu : u ∈ UC A n (r+1)) (x : Fin r → A) :
    col h x * u * (col h x)⁻¹ ∈ UC A n (r+1) := by
  have h1 := col_uc h x
  have h2 := UC.le (Nat.le_succ r) hu
  rw [col_inv]
  apply cut_next h ((UC A n r).mul_mem ((UC A n r).mul_mem h1 h2) (col_uc _ _))
  intro i
  rw [extract_add h ((UC A n r).mul_mem h1 h2) (col_uc _ _),extract_add h h1 h2,
    extract_col,extract_col,hu.2 (slot h) (Nat.lt_succ_self r),
    one_apply_ne (show pre h i ≠ slot h by intro e;exact i.isLt.ne (congrArg Fin.val e)), add_zero,Pi.neg_apply,add_neg_cancel]

theorem col_map (δ : F →+* A) (h : r < n) (x : Fin r → F) :
    GeneralLinearGroup.map δ (col h x) = col h (fun i => δ (x i)) := by
  apply Units.ext
  ext i j
  change δ ((col h x).val i j) = _
  simp only [col_apply,colMat,of_apply,Matrix.one_apply]
  split_ifs <;> simp

theorem tower_mean (k : Type) [Field k] [Fintype k] [Module k A] :
    Nonempty (Mean (Gr A n) (· ∈ UC A n r)) := by
  by_cases hr : n ≤ r
  · rw [UC.bot hr]
    exact ⟨Mean.trivial _⟩
  have H (a : ℕ) (ha : a ≤ n) : Nonempty (Mean (Gr A n) (· ∈ UC A n a)) := by
    induction ha using Nat.decreasingInduction with
    | self =>
      rw [UC.bot le_rfl]
      exact ⟨Mean.trivial _⟩
    | of_succ a ha ih =>
      obtain ⟨M⟩ := ih
      obtain ⟨C⟩ := Mean.abelian k (col (A := A) ha) (col_add ha)
      refine ⟨M.join C ?_ ?_ ?_⟩
      · rintro x _ hx ⟨y,rfl⟩
        exact (UC A n a).mul_mem (UC.le (Nat.le_succ a) hx) (col_uc ha y)
      · intro x hx
        obtain ⟨u,hu,y,e⟩ := col_split ha hx
        exact ⟨u,_,hu,⟨y,rfl⟩,e⟩
      rintro x _ hx ⟨y,rfl⟩
      exact col_norm ha hx y
  exact H r (by omega)
end
end GlobalGL

namespace GlobalGL
noncomputable section
open Matrix hiding mul_inv_rev inv_inj
open AdelicHN Finset
variable {A F : Type} [CommRing A] [Field F] {O : Subring A} {δ : F →+* A}
  {n r : ℕ} {u v : Gr A n}

def bound (O : Subring A) (g : Gr A n) (H J : Subgroup (Gr A n)) :=
  H ⊓ J.comap (MulAut.conj g).toMonoidHom

theorem UC.cover (L : Lattice O δ) (n r : ℕ) :
    ∃ g : Gr A n, ∀ x ∈ UC A n r, ∃ a ∈ UC A n r ⊓ Rat δ n,
      ∃ y ∈ bound O g (UC A n r) (compactGroup O n), x = a*y := by
  obtain ⟨t,ht,ht'⟩ := L.clear L.cover.val
  let p := fun i : Fin n => t^(n-i.val)
  let g : Gr A n := AdelicHN.torus p
  have e (i j : Fin n) (h : i < j) : (p i).val * L.cover.val * (p j).inv ∈ O := by
    have hp : p i = (t^(j.val-i.val-1))*t*(p j) := by
      unfold p
      rw [← pow_succ,← pow_add]
      congr 1
      omega
    rw [hp,Units.val_mul,Units.val_mul,show (t^(j.val-i.val-1) : Aˣ).val*t.val*(p j).val*L.cover.val*(p j).inv =
       (t^(j.val-i.val-1) : Aˣ).val*(t.val*L.cover.val)*((p j).val*(p j).inv) by ring,
       Units.val_inv,mul_one,Units.val_pow_eq_pow_val]
    exact O.mul_mem (O.pow_mem ht _) ht'
  have aux {X : MatA A n} (hx : ∀ i j, i < j → X i j ∈ Tube O L.cover)
      (he : ∀ i j, ¬i < j → X i j = (1 : MatA A n) i j) :
      clean O (g.val*X*g.inv) := by
    intro i j
    change (Matrix.diagonal (fun i => (p i).val) * X * Matrix.diagonal (fun i => (p i).inv)) i j ∈ O
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases h : i < j
    · obtain ⟨z,hz,hh⟩ := tub.mp (hx _ _ h)
      rw [hh,show (p i).val*(L.cover.val*z)*(p j).inv =
        (p i).val*L.cover.val*(p j).inv*z by ring]
      exact O.mul_mem (e i j h) hz
    rw [he _ _ h,Matrix.one_apply]
    split
    · subst j;rw [mul_one,Units.val_inv];exact O.one_mem
    simp
  have small {a} (ha : a < n) (x : Fin a → A) (hx : ∀ i, x i ∈ Tube O L.cover) :
      g*col ha x*g⁻¹ ∈ compactGroup O n := by
    have h (y : Fin a → A) (hy : ∀ i, y i ∈ Tube O L.cover) :
        clean O (g.val*(col ha y).val*g.inv) := by
      refine aux ?_ ?_
      · intro i j hij
        rw [col_apply,one_apply_ne hij.ne,zero_add]
        simp only [colMat,of_apply]
        split_ifs <;> first | exact hy _ | exact (Tube O L.cover).zero_mem
      intro i j hij
      rw [col_apply,col_block ha y _ _ (by omega),add_zero]
    apply (mem_compact _ _).mpr
    refine ⟨h x hx,?_⟩
    change clean O (g.val*(((col ha x)⁻¹).val*g.inv))
    rw [← mul_assoc,col_inv]
    exact h _ fun i => (Tube O L.cover).neg_mem (hx i)
  refine ⟨g,?_⟩
  have step (b : ℕ) (hb : n ≤ b) : ∀ x ∈ UC A n b, ∃ a ∈ UC A n b ⊓ Rat δ n,
      ∃ y ∈ bound O g (UC A n b) (compactGroup O n), x = a*y := by
    intro x hx
    rw [UC.bot hb] at hx
    exact ⟨1,Subgroup.one_mem _,1,Subgroup.one_mem _,by rw [show x = 1 from hx,one_mul]⟩
  by_cases hr : n ≤ r
  · exact step r hr
  have hr' : r ≤ n := by omega
  clear hr
  induction hr' using Nat.decreasingInduction with
  | self => exact step _ le_rfl
  | of_succ j hj ih =>
    intro v hv
    obtain ⟨z,hz,x,rfl⟩ := col_split hj hv
    choose a ha using fun i => L.approx (x i)
    let b := fun i => δ (a i)
    let u := col hj b
    have u0 : u ∈ UC A n j ⊓ Rat δ n := ⟨col_uc _ _,⟨_,col_map δ hj a⟩⟩
    have hm : u⁻¹*z*u ∈ UC A n (j+1) := by
      simpa only [u,col_inv,neg_neg] using col_norm hj hz (-b)
    obtain ⟨c,hc,y,hy,he⟩ := ih _ hm
    refine ⟨u*c,⟨(UC A n j).mul_mem u0.1 (UC.le (Nat.le_succ j) hc.1),
      (Rat δ n).mul_mem u0.2 hc.2⟩,y*col hj (x-b),⟨(UC A n j).mul_mem
      (UC.le (Nat.le_succ j) hy.1) (col_uc _ _),?_⟩,?_⟩
    · change g*(y*col hj (x-b))*g⁻¹ ∈ compactGroup O n
      rw [show g*(y*col hj (x-b))*g⁻¹ = (g*y*g⁻¹)*(g*col hj (x-b)*g⁻¹) by group]
      exact (compactGroup O n).mul_mem hy.2 (small hj _ ha)
    rw [← mul_assoc, mul_assoc u c y,← he,show u*(u⁻¹*z*u) = z*u by group,
      mul_assoc, show u*col hj (x-b) = col hj x by unfold u;rw [← col_add,add_sub_cancel]]

theorem UC.window (L : Lattice O δ) (n r : ℕ) (d : Aˣ) :
    ∃ (B C : Subgroup (Gr A n)) (b : Aˣ),
      Window (UC A n r) (UC A n r ⊓ Rat δ n) B C ∧
      UC A n r ⊓ level O n b ≤ C ∧ C ≤ UC A n r ⊓ level O n d := by
  obtain ⟨g,hg⟩ := UC.cover L n r
  obtain ⟨e,he⟩ := L.conjugate g d
  obtain ⟨b,hb⟩ := L.conjugate g⁻¹ e
  let B := bound O g (UC A n r) (compactGroup O n)
  let C := bound O g (UC A n r) (level O n e)
  refine ⟨B,C,b,⟨inf_le_left,hg,?_,?_⟩,?_,?_⟩
  · intro y hy z hz
    refine ⟨(UC A n r).mul_mem ((UC A n r).mul_mem ((UC A n r).inv_mem hy.1) hz.1) hy.1,?_⟩
    change g*(y⁻¹*z*y)*g⁻¹ ∈ level O n e
    have ht : g*y*g⁻¹ ∈ compactGroup O n := hy.2
    have hz' : g*z*g⁻¹ ∈ level O n e := hz.2
    convert level_normal _ ((compactGroup O n).inv_mem ht) hz' using 1
    group
  · obtain ⟨T,hT,c,hc⟩ := level_code L.coding e n
    refine ⟨T,hT,fun x => c (g*x*g⁻¹),fun x hx y hy h => ⟨(UC A n r).mul_mem
      ((UC A n r).inv_mem hx.1) hy.1,?_⟩⟩
    change g*(x⁻¹*y)*g⁻¹ ∈ level O n e
    rw [show g*(x⁻¹*y)*g⁻¹ = (g*x*g⁻¹)⁻¹*(g*y*g⁻¹) by group]
    exact hc _ hx.2 _ hy.2 h
  · intro x hx
    exact ⟨hx.1,show g*x*g⁻¹ ∈ level O n e by simpa only [inv_inv] using hb _ hx.2⟩
  intro x hx
  refine ⟨hx.1,?_⟩
  change x ∈ level O n d
  simpa only [inv_mul_cancel_left,mul_assoc,inv_mul_cancel,mul_inv_cancel,mul_one] using
    he (g*x*g⁻¹) hx.2

theorem mean_unique (L : Lattice O δ) (μ ν : Mean (Gr A n) (· ∈ UC A n r))
    (f : Gr A n → ℂ) (h : ∀ a ∈ UC A n r ⊓ Rat δ n, ∀ x ∈ UC A n r, f (a*x) = f x)
    (d : Aˣ) (hp : ∀ x ∈ UC A n r, ∀ b ∈ UC A n r ⊓ level O n d, f (x*b) = f x) :
    μ.ev f = ν.ev f := by
  obtain ⟨B,C,_,w,_,hc⟩ := UC.window L n r d
  apply w.unique μ ν
  rintro x _ y hy ⟨a,ha,b,hb,rfl⟩
  rw [hp _ ((UC A n r).mul_mem ha.1 hy) _ (hc hb),h a ha _ hy]

end
end GlobalGL

namespace GlobalGL
noncomputable section
open Matrix hiding mul_inv_rev inv_inj
open AdelicHN Finset
variable {A F : Type} [CommRing A] [Field F] {O : Subring A} {δ : F →+* A}
  {n r : ℕ} {u v : Gr A n} {d : Aˣ} {ψ : AddChar A ℂ}

theorem neat (hd : ∀ a, δ a ∈ Tube O d → a = 0) (hu : Upper u)
    {γ : Gr A n} (hg : Upper γ) (hr : γ ∈ Rat δ n)
    (hk : u⁻¹*γ*u ∈ level O n d) : γ = 1 := by
  let v := u⁻¹*γ*u
  have hv : Upper v := upper_mul (upper_mul (upper_inv hu) hg) hu
  have h : (γ.val-1)*u.val = u.val*(v.val-1) := by
    rw [sub_mul,mul_sub,Matrix.one_mul,Matrix.mul_one,← Units.val_mul,← Units.val_mul,
      show u*v = γ*u by unfold v;group]
  have vanish (l : ℕ) : ∀ i j : Fin n, j.val ≤ i.val + l →
      (γ.val-1) i j = 0 ∧ (v.val-1) i j = 0 := by
    induction l with
    | zero =>
      intro i j hij
      by_cases e : i = j
      · subst j
        simp only [Matrix.sub_apply,one_apply_eq,hg.1,hv.1,sub_self,and_self]
      have hj : j < i := by omega
      simp only [Matrix.sub_apply,one_apply_ne e,hg.2 i j hj,hv.2 i j hj,sub_self,and_self]
    | succ l ih =>
      intro i j hj
      have a := congrArg (fun m : MatA A n => m i j) h
      have left : ((γ.val-1)*u.val) i j = (γ.val-1) i j := by
        rw [Matrix.mul_apply,sum_eq_single_of_mem j (mem_univ j),hu.1,mul_one]
        intro k _ hkj
        rcases hkj.lt_or_gt with t|t
        · rw [(ih i k (by omega)).1,zero_mul]
        rw [hu.2 _ _ t,mul_zero]
      have right' : (u.val*(v.val-1)) i j = (v.val-1) i j := by
        rw [Matrix.mul_apply,sum_eq_single_of_mem i (mem_univ i),hu.1,one_mul]
        intro k _ hki
        rcases hki.lt_or_gt with t|t
        · rw [hu.2 _ _ t,zero_mul]
        rw [(ih k j (by omega)).2,mul_zero]
      have e := left.symm.trans (a.trans right')
      have hq : (γ.val-1) i j ∈ Tube O d := e.symm ▸ (show (v.val-1) i j ∈ Tube O d from hk.2 i j)
      obtain ⟨x,hx⟩ := hr
      have eq : δ ((x.val-1) i j) = (γ.val-1) i j := by
        rw [← hx,Matrix.sub_apply,Matrix.sub_apply,map_sub,Matrix.one_apply,Matrix.one_apply]
        split <;> simp <;> rfl
      have h0 : (x.val-1) i j = 0 := hd _ (by rw [eq];exact hq)
      rw [← e,← eq,h0,map_zero]
      exact ⟨rfl,rfl⟩
  exact Units.ext (sub_eq_zero.mp (Matrix.ext fun i j => (vanish n i j (by omega)).1))

def lo (i : Fin (n-1)) : Fin n := ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
def hi (i : Fin (n-1)) : Fin n := ⟨i.val+1,Nat.add_lt_of_lt_sub i.isLt⟩
def phase (ψ : AddChar A ℂ) (u : Gr A n) := ∏ i : Fin (n-1), ψ (u.val (lo i) (hi i))

theorem phase_mul (ψ : AddChar A ℂ) (hu : Upper u) (hv : Upper v) :
    phase ψ (u*v) = phase ψ u * phase ψ v := by
  unfold phase
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [upper_simple hu hv _ _ rfl,ψ.map_add_eq_mul]

theorem phase_one (ψ : AddChar A ℂ) : phase ψ (1 : Gr A n) = 1 := by
  apply prod_eq_one
  intro i _
  rw [Units.val_one,one_apply_ne (show lo i ≠ hi i by intro e;exact (Nat.ne_of_lt (Nat.lt_succ_self i.val)) (congrArg Fin.val e)),ψ.map_zero_eq_one]

theorem phase_rat (h : Rational δ ψ d O) (hu : u ∈ Rat δ n) : phase ψ u = 1 := by
  obtain ⟨x,rfl⟩ := hu
  exact prod_eq_one fun i _ => h.left (x.val (lo i) (hi i))

theorem phase_level (h : Rational δ ψ d O) (hu : u ∈ level O n d) : phase ψ u = 1 := by
  apply prod_eq_one
  intro i _
  have a := hu.2 (lo i) (hi i)
  rw [Matrix.sub_apply,one_apply_ne (show lo i ≠ hi i by intro e;exact (Nat.ne_of_lt (Nat.lt_succ_self i.val)) (congrArg Fin.val e)),sub_zero] at a
  exact h.ball _ a

theorem Rational.unitary (h : Rational δ ψ d O) (L : Lattice O δ) (x : A) :
    star (ψ x) * ψ x = 1 := by
  classical
  obtain ⟨χ,hχ⟩ := h.factor
  let _ := L.finitePQ d
  let _ := Fintype.ofFinite (PQ O δ d)
  rw [← hχ]
  have he := χ.norm_apply (x : PQ O δ d)
  rw [show star (χ (x : PQ O δ d)) = (χ (x : PQ O δ d))⁻¹ from (Complex.inv_eq_conj he).symm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mp (he.trans_ne one_ne_zero))]

theorem phase_unit (h : Rational δ ψ d O) (L : Lattice O δ) (u : Gr A n) :
    star (phase ψ u) * phase ψ u = 1 := by
  unfold phase
  rw [star_prod,← prod_mul_distrib]
  exact prod_eq_one fun _ _ => h.unitary L _

abbrev UMean (A : Type) [CommRing A] (n r : ℕ) := Mean (Gr A n) (· ∈ UC A n r)

def integrand (ψ : AddChar A ℂ) (f : Gr A n → ℂ) (g u : Gr A n) :=
  f (u*g) * star (phase ψ u)

def coeff (M : UMean A n r) (ψ : AddChar A ℂ) :
    (Gr A n → ℂ) →ₗ[ℂ] (Gr A n → ℂ) where
  toFun f g := M.ev (integrand ψ f g)
  map_add' f h := by
    funext g
    change M.ev (integrand ψ (f+h) g) = M.ev (integrand ψ f g) + M.ev (integrand ψ h g)
    rw [← map_add]
    congr 1
    ext1 u
    simp only [integrand,Pi.add_apply,add_mul]
  map_smul' c f := by
    funext g
    change M.ev (integrand ψ (c • f) g) = c • M.ev (integrand ψ f g)
    rw [← map_smul]
    congr 1
    ext1 u
    simp only [integrand,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem coeff_right (M : UMean A n r) (ψ : AddChar A ℂ) : Transforms (coeff M ψ) := by
  intro u g f
  change M.ev (integrand ψ (right u f) g) = M.ev (integrand ψ f (g*u))
  apply M.supp
  intro x _
  unfold integrand right
  rw [mul_assoc]

theorem coeff_left (M : UMean A n r) (h : Rational δ ψ d O) (L : Lattice O δ)
    (f : Gr A n → ℂ) (g : Gr A n) (hu : u ∈ UC A n r) :
    coeff M ψ f (u*g) = phase ψ u * coeff M ψ f g := by
  change M.ev (integrand ψ f (u*g)) = phase ψ u • M.ev (integrand ψ f g)
  rw [← M.right (integrand ψ f g) u hu,← map_smul]
  apply M.supp
  intro x hx
  simp only [integrand,phase_mul ψ hx.1 hu.1,star_mul,Pi.smul_apply,smul_eq_mul,mul_assoc]
  linear_combination -(f (x * (u*g)) * star (phase ψ x)) * (phase_unit h L u)

def Auto (δ : F →+* A) (f : Gr A n → ℂ) := ∀ a ∈ Rat δ n, ∀ g, f (a*g) = f g

theorem integrand_rat {f : Gr A n → ℂ} (ha : Auto δ f) (h : Rational δ ψ d O)
    (g : Gr A n) (a) (ha' : a ∈ UC A n r ⊓ Rat δ n) (x) (hx : x ∈ UC A n r) :
    integrand ψ f g (a*x) = integrand ψ f g x := by
  simp only [integrand,mul_assoc,ha a ha'.2,phase_mul ψ ha'.1.1 hx.1,phase_rat h ha'.2,one_mul]

theorem integrand_level {f : Gr A n → ℂ} (hf : Fixed O f) (h : Rational δ ψ d O)
    (L : Lattice O δ) (g : Gr A n) (r : ℕ) :
    ∃ e, ∀ x ∈ UC A n r, ∀ y ∈ UC A n r ⊓ level O n e,
      integrand ψ f g (x*y) = integrand ψ f g x := by
  obtain ⟨a,ha⟩ := hf.translate L g
  obtain ⟨b,hb,hb'⟩ := L.meet a d
  refine ⟨b,fun x hx y hy => ?_⟩
  have e : f (x*y*g) = f (x*g) := ha x y (level_mono hb hy.2)
  simp only [integrand,e,phase_mul ψ hx.1 hy.1.1,phase_level h (level_mono hb' hy.2),mul_one]

theorem coeff_unique {f : Gr A n → ℂ} (ha : Auto δ f) (hf : Fixed O f)
    (h : Rational δ ψ d O) (L : Lattice O δ) (g : Gr A n) (M N : UMean A n r) :
    coeff M ψ f g = coeff N ψ f g := by
  obtain ⟨e,he⟩ := integrand_level hf h L g r
  exact mean_unique L M N _ (integrand_rat ha h g) e he

end
end GlobalGL

namespace GlobalGL
noncomputable section
open Matrix hiding mul_inv_rev inv_inj
open AdelicHN Finset
variable {A F : Type} [CommRing A] [Field F] {O : Subring A} {δ : F →+* A}
  {n r : ℕ} {u v : Gr A n} {d : Aˣ} {ψ : AddChar A ℂ}


def Regular (O : Subring A) (K : Subgroup (Gr A n)) :=
  K ≤ compactGroup O n ∧ ∃ b, level O n b ≤ K

theorem realization {f : Gr A n → ℂ} (ha : Auto δ f) (hf : Fixed O f)
    (h : Rational δ ψ d O) (L : Lattice O δ) (g : Gr A n) (M : UMean A n 0) :
    let U := UC A n 0
    let Γ := (Rat δ n).comap U.subtype
    ∃ (U0 : Subgroup U) (S : Finset U),
        U0 ≤ (compactGroup O n).comap U.subtype ∧
        (∃ K : Subgroup (Gr A n), Regular O K ∧ K.comap U.subtype ≤ U0) ∧
        (∀ u : U, ∀ γ ∈ Γ, u⁻¹ * γ * u ∈ U0 → γ = 1) ∧
        (∀ u : U, ∀ u0 ∈ U0, integrand ψ f g (u*u0).val = integrand ψ f g u.val) ∧
        (∀ u : U, ∃! s, s ∈ S ∧ ∃ γ ∈ Γ, ∃ u0 ∈ U0, u = γ*s*u0) ∧
        coeff M ψ f g = (S.card : ℂ)⁻¹ * ∑ s ∈ S, integrand ψ f g s.val := by
  classical
  intro U Γ
  obtain ⟨d₀,h₀⟩ := integrand_level hf h L g 0
  obtain ⟨t,ht⟩ := L.separation
  obtain ⟨b,hb,hs⟩ := L.meet d₀ t
  obtain ⟨B,C,c,w,hc,he⟩ := UC.window L n 0 b
  obtain ⟨R⟩ := w.samples
  let emb : (↥R.s) ↪ U := ⟨fun x => ⟨x.val,R.good _ x.property⟩,
    fun _ _ e => Subtype.ext (congrArg (fun q : U => q.val) e)⟩
  let S := R.s.attach.map emb
  have smem (x : U) : x ∈ S ↔ x.val ∈ R.s := by
    constructor
    · intro hx
      obtain ⟨y,_,rfl⟩ := mem_map.mp hx
      exact y.property
    intro hx
    exact mem_map.mpr ⟨⟨x.val,hx⟩,mem_attach _ _,rfl⟩
  let D : Subgroup U := C.comap U.subtype
  have lift (x y : U) : (∃ γ ∈ Γ, ∃ u0 ∈ D, x = γ*y*u0) ↔ Cos (U ⊓ Rat δ n) C x.val y.val := by
    constructor
    · rintro ⟨a,ha,z,hz,rfl⟩
      exact ⟨a.val,⟨a.property,ha⟩,z.val,hz,rfl⟩
    rintro ⟨a,ha,z,hz,eq⟩
    exact ⟨⟨a,ha.1⟩,ha.2,⟨z,(he hz).1⟩,hz,Subtype.ext eq⟩
  refine ⟨D,S,fun x hx => (he (show x.val ∈ C from hx)).2.1,?_,?_,?_,?_,?_⟩
  · exact ⟨level O n c,⟨fun _ hz => hz.1,c,le_rfl⟩,fun x hx => hc ⟨x.property,hx⟩⟩
  · intro u γ hγ e
    have hh : u.val⁻¹*γ.val*u.val ∈ C := e
    exact Subtype.ext (neat ht u.property.1 γ.property.1 hγ (level_mono hs (he hh).2))
  · intro u x hx
    exact h₀ u.val u.property x.val ⟨x.property,level_mono hb (he (show x.val ∈ C from hx)).2⟩
  · intro u
    obtain ⟨x,⟨hx,eq⟩,hu⟩ := R.rep _ u.property
    exact ⟨⟨x,R.good _ hx⟩,⟨(smem _).mpr hx,(lift _ _).mpr eq⟩,fun y hy =>
      Subtype.ext (hu _ ⟨(smem y).mp hy.1,(lift _ _).mp hy.2⟩)⟩
  · have hv : ∀ x ∈ U, ∀ y ∈ U, Cos (U ⊓ Rat δ n) C x y →
        integrand ψ f g x = integrand ψ f g y := by
      rintro x _ y hy ⟨a,ha',z,hz,rfl⟩
      rw [h₀ _ (U.mul_mem ha'.1 hy) _ ⟨(he hz).1,level_mono hb (he hz).2⟩,integrand_rat ha h g a ha' y hy]
    change M.ev (integrand ψ f g) = _
    rw [w.integral R M _ hv]
    unfold S
    rw [Finset.card_map,Finset.card_attach,Finset.sum_map]
    exact congrArg _ (Finset.sum_attach R.s (integrand ψ f g)).symm
end
end GlobalGL

namespace GlobalGL
noncomputable section
open Matrix hiding mul_inv_rev inv_inj
open AdelicHN Finset
variable {A F : Type} [CommRing A] [Field F] {O : Subring A} {δ : F →+* A}
  {n r : ℕ} {u v : Gr A n} {d : Aˣ} {ψ : AddChar A ℂ}


theorem trans_deep {X : MatA A n} (h : Block r X) (hd : d.val ∈ O)
    (hz : Deep O d X) : trans h ∈ level O n d := by
  have he := hz.toClean hd
  refine ⟨(mem_compact _ _).mpr ⟨fun i j => O.add_mem (clean_one O i j) (he i j),
    fun i j => O.add_mem (clean_one O i j) (O.neg_mem (he i j))⟩,?_⟩
  change Deep O d (1+X-1)
  rwa [add_sub_cancel_left]

theorem col_deep (hr : r < n) (hd : d.val ∈ O) (x : Fin r → A)
    (h : ∀ i, x i ∈ Tube O d) : col hr x ∈ level O n d := by
  refine trans_deep (col_block hr x) hd ?_
  intro i j
  simp only [colMat,of_apply]
  split_ifs <;> first | exact h _ | exact (Tube O d).zero_mem

def cuspLevel (δ : F →+* A) (N K : Subgroup (Gr A n)) (g : Gr A n) : Subgroup N :=
  (Rat δ n).comap N.subtype ⊔ (K.map (MulAut.conj g).toMonoidHom).comap N.subtype

def Vanish (δ : F →+* A) (K : Subgroup (Gr A n)) (f : Gr A n → ℂ) :=
  ∀ r, 1 ≤ r → r < n → ∀ g : Gr A n, let N := radical A n r
  ∀ S : Finset (N ⧸ cuspLevel δ N K g), (∀ x, x ∈ S) →
    ∑ x ∈ S, f (x.out.val*g) = 0

abbrev RMean (A : Type) [CommRing A] (n r : ℕ) := Mean (Gr A n) (· ∈ radical A n r)

theorem radical_comm (hu : u ∈ radical A n r) (hv : v ∈ radical A n r) : u*v = v*u := by
  rw [radical_eq] at hu hv
  obtain ⟨X,hx,rfl⟩ := hu
  obtain ⟨Y,hy,rfl⟩ := hv
  rw [trans_add,trans_add]
  exact Units.ext (congrArg (fun m => 1+m) (add_comm X Y))

theorem radical_uc : radical A n r ≤ UC A n r := by
  rw [radical_eq]
  rintro _ ⟨X,hx,rfl⟩
  refine ⟨⟨fun i => ?_,fun i j hij => ?_⟩,fun j hj i => ?_⟩
  · change (1+X) i i = 1
    rw [Matrix.add_apply,hx i i (by omega),one_apply_eq,add_zero]
  · change (1+X) i j = 0
    rw [Matrix.add_apply,hx i j (by omega),one_apply_ne hij.ne',add_zero]
  change (1+X) i j = _
  rw [Matrix.add_apply,hx i j (by omega),add_zero]

theorem radical_mean (k : Type) [Field k] [Fintype k] [Module k A] :
    Nonempty (RMean A n r) := by
  classical
  let m : MatA A n → MatA A n := fun x => of fun i j => if i.val < r ∧ r ≤ j.val then x i j else 0
  have b (x) : Block r (m x) := fun i j h => by simp [m,h]
  let t := fun x => trans (b x)
  have add (x y) : t (x+y) = t x*t y := by
    unfold t
    rw [trans_add]
    apply Units.ext
    change 1 + m (x+y) = 1 + (m x + m y)
    congr 1
    ext i j
    simp only [m,of_apply,Matrix.add_apply]
    split <;> simp
  obtain ⟨M⟩ := Mean.abelian k t add
  refine ⟨M.replace (fun g => ?_)⟩
  rw [radical_eq]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,b x,rfl⟩
  rintro ⟨x,hx,rfl⟩
  refine ⟨x,Units.ext ?_⟩
  change 1+m x = 1+x
  congr 1
  ext i j
  simp only [m,of_apply]
  split
  · rfl
  next e => exact (hx i j e).symm

theorem quotient_finite (L : Lattice O δ) {K : Subgroup (Gr A n)} (hK : Regular O K)
    (g : Gr A n) (r : ℕ) : Finite (radical A n r ⧸ cuspLevel δ (radical A n r) K g) := by
  classical
  obtain ⟨a,ha⟩ := hK.2
  obtain ⟨b,hb⟩ := L.conjugate g a
  obtain ⟨d,hd,h⟩ := L.integral b
  let N := radical A n r
  let H := cuspLevel δ N K g
  let _ := L.finitePQ d
  let p : N → Fin n → Fin n → PQ O δ d := fun x i j => (x.val.val i j : PQ O δ d)
  have aux (x y : N) (he : p x = p y) : x⁻¹*y ∈ H := by
    let z := x⁻¹*y
    have hz : z.val ∈ transGroup A n r := by rw [← radical_eq];exact z.property
    obtain ⟨X,hx,hz'⟩ := hz
    have hp : ∀ i j, ∃ c : F, X i j - δ c ∈ Tube O d := by
      have ht : x.val ∈ transGroup A n r := by rw [← radical_eq];exact x.property
      obtain ⟨Y,hy,hex⟩ := ht
      have ey : y.val = trans (hy.add hx) := by
        rw [← trans_add hy hx,← hex,← hz']
        change y.val = x.val*(x.val⁻¹*y.val)
        rw [mul_inv_cancel_left]
      intro i j
      obtain ⟨c,hc⟩ := peq.mp (show (y.val.val i j : PQ O δ d) = (x.val.val i j : PQ O δ d) from
        (congrFun (congrFun he i) j).symm)
      rw [ey,hex] at hc
      change (1+(Y+X)) i j - (1+Y) i j - δ c ∈ Tube O d at hc
      rw [← Matrix.sub_apply,← add_assoc,add_sub_cancel_left] at hc
      exact ⟨c,hc⟩
    choose w hw using hp
    let Y : MatA F n := of fun i j => if i.val < r ∧ r ≤ j.val then w i j else 0
    let Z := Y.map δ
    have hy : Block r Y := fun i j hij => by simp [Y,hij]
    have hh : Block r Z := fun i j hij => by simp [Z,hy i j hij]
    have hq : Deep O d (X-Z) := by
      intro i j
      by_cases e : i.val < r ∧ r ≤ j.val
      · simpa [Z,Y,e] using hw i j
      rw [Matrix.sub_apply,hx _ _ e,hh _ _ e,sub_zero]
      exact (Tube O d).zero_mem
    have hw' : Block r (X-Z) := by rw [sub_eq_add_neg];exact hx.add hh.neg
    have s (X : MatA A n) (hh : Block r X) : trans hh ∈ N := by
      unfold N;rw [radical_eq];exact ⟨X,hh,rfl⟩
    let u : N := ⟨trans hh,s _ hh⟩
    let v : N := ⟨trans hw',s _ hw'⟩
    have heq : x⁻¹*y = u*v := by
      apply Subtype.ext
      change z.val = AdelicHN.trans hh * AdelicHN.trans hw'
      rw [hz',trans_add]
      exact Units.ext (congrArg (fun m => 1+m) (show X = Z+(X-Z) by abel))
    rw [heq]
    apply H.mul_mem
    · apply (show (Rat δ n).comap N.subtype ≤ H from le_sup_left)
      refine ⟨trans hy,Units.ext ?_⟩
      ext i j
      change δ ((1+Y) i j) = (1+Z) i j
      simp only [Matrix.add_apply,Matrix.one_apply,map_add,Z,Matrix.map_apply]
      split <;> simp
    apply (show (K.map (MulAut.conj g).toMonoidHom).comap N.subtype ≤ H from le_sup_right)
    exact ⟨_,ha (hb _ (level_mono h (trans_deep hw' hd hq))),show g*(g⁻¹*v.val*g)*g⁻¹ = v.val by group⟩
  apply Finite.of_injective (fun x : N ⧸ H => p x.out)
  intro x y he
  exact (QuotientGroup.out_eq' x).symm.trans ((QuotientGroup.eq.mpr (aux x.out y.out he)).trans
    (QuotientGroup.out_eq' y))

end
end GlobalGL

namespace GlobalGL
noncomputable section
open Matrix hiding mul_inv_rev inv_inj
open AdelicHN Finset
variable {A F : Type} [CommRing A] [Field F] {O : Subring A} {δ : F →+* A}
  {n r : ℕ} {u v : Gr A n} {d : Aˣ} {ψ : AddChar A ℂ}

theorem zero_of_samples {G : Type} [Group G] (N : Subgroup G) (H : Subgroup N)
    (M : Mean G (· ∈ N)) (f : G → ℂ)
    (hp : ∀ x : N, ∀ y ∈ H, f (x.val*y.val) = f x.val)
    [Finite (N ⧸ H)] (hz : ∀ S : Finset (N ⧸ H), (∀ x, x ∈ S) →
      ∑ x ∈ S, f x.out.val = 0) : M.ev f = 0 := by
  classical
  let X := N ⧸ H
  let _ := Fintype.ofFinite X
  let g := fun i : X => fun x : G => f (x*i.out.val)
  have he : M.ev (∑ i, g i) = 0 := by
    rw [← map_zero M.ev]
    apply M.supp
    intro x hx
    let a : N := ⟨x,hx⟩
    rw [Finset.sum_apply]
    apply Eq.trans _ (hz univ mem_univ)
    refine Fintype.sum_equiv (MulAction.toPerm a : Equiv.Perm X) _ _ ?_
    intro i
    let b := (a • i).out
    have hh : b⁻¹*(a*i.out) ∈ H :=
      QuotientGroup.eq.mp ((QuotientGroup.out_eq' (a • i)).trans (MulAction.Quotient.mk_smul_out H a i).symm)
    have e := hp b _ hh
    rw [← Subgroup.coe_mul,mul_inv_cancel_left] at e
    exact e
  rw [map_sum,Finset.sum_congr rfl (fun i _ => M.right f _ i.out.property),
    Finset.sum_const,nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (card_ne_zero.mpr univ_nonempty))

def periods {G : Type} [Group G] (f : G → ℂ) : Subgroup G where
  carrier := {a | ∀ x, f (x*a) = f x}
  one_mem' := fun x => by rw [mul_one]
  mul_mem' := by intro a b ha hb x;rw [← mul_assoc,hb,ha]
  inv_mem' := by intro a ha x;exact ((congrArg f (inv_mul_cancel_right x a)).symm.trans (ha (x*a⁻¹))).symm

structure Cuspidal (O : Subring A) (δ : F →+* A) (f : Gr A n → ℂ) : Prop where
  invariant : Auto δ f
  smooth : Fixed O f
  zero : ∀ r, 1 ≤ r → r < n → ∀ M : RMean A n r, ∀ g, M.ev (fun x => f (x*g)) = 0

theorem cusp_from_level {K : Subgroup (Gr A n)} {f : Gr A n → ℂ}
    (L : Lattice O δ) (hk : Regular O K) (ha : Auto δ f)
    (hf : ∀ h ∈ K, ∀ g, f (g*h) = f g) (hv : Vanish δ K f) : Cuspidal O δ f := by
  obtain ⟨d,hd⟩ := hk.2
  refine ⟨ha,⟨d,fun g h hh => hf h (hd hh) g⟩,?_⟩
  intro r hr hr' M g
  let N := radical A n r
  let H := cuspLevel δ N K g
  let _ := quotient_finite L hk g r
  refine zero_of_samples N H M (fun x => f (x*g)) ?_ (hv r hr hr' g)
  have sub : H ≤ periods (fun x : N => f (x.val*g)) := by
    apply sup_le
    · intro a h x
      change f (x.val*a.val*g) = _
      rw [radical_comm x.property a.property,mul_assoc,ha a.val h]
    intro a h x
    obtain ⟨u,hu,he⟩ := h
    change g*u*g⁻¹ = a.val at he
    change f (x.val*a.val*g) = f (x.val*g)
    rw [← he,show x.val*(g*u*g⁻¹)*g = x.val*g*u by group,hf _ hu]
  exact fun x h hh => sub hh x

theorem Cuspidal.sub {f f' : Gr A n → ℂ} (h : Cuspidal O δ f) (h' : Cuspidal O δ f')
    (L : Lattice O δ) : Cuspidal O δ (f-f') := by
  refine ⟨fun a ha g => by simp only [Pi.sub_apply,h.invariant a ha,h'.invariant a ha],
    h.smooth.sub h'.smooth L,fun r hr hr' M g => ?_⟩
  change M.ev ((fun x => f (x*g)) - (fun x => f' (x*g))) = 0
  rw [map_sub,h.zero r hr hr' M g,h'.zero r hr hr' M g,sub_self]

end
end GlobalGL

namespace GlobalGL
noncomputable section
open Matrix hiding mul_inv_rev inv_inj
open AdelicHN Finset
variable {A F : Type} [CommRing A] [Field F] {O : Subring A} {δ : F →+* A}
  {n r : ℕ} {u v : Gr A n} {d : Aˣ} {ψ : AddChar A ℂ}

def Tail (r : ℕ) (u : Gr A n) := ∀ i : Fin n, r ≤ i.val → ∀ j, u.val i j = (1 : MatA A n) i j

theorem Tail.apply {b : Gr A n} (hb : Tail r b) (X : MatA A n) (i : Fin n)
    (hi : r ≤ i.val) (j : Fin n) : (b.val*X) i j = X i j := by
  rw [Matrix.mul_apply]
  simp only [hb i hi,← Matrix.mul_apply,Matrix.one_mul]

theorem Tail.mul (hu : Tail r u) (hv : Tail r v) : Tail r (u*v) :=
  fun i h j => (hu.apply _ i h j).trans (hv i h j)

theorem Tail.inv (hu : Tail r u) : Tail r u⁻¹ := by
  intro i h j
  have he := hu.apply u.inv i h j
  rw [u.val_inv] at he
  exact he.symm

theorem Tail.map {u : Gr F n} (hu : Tail r u) (δ : F →+* A) :
    Tail r (GeneralLinearGroup.map δ u) := by
  intro i hi j
  change δ (u.val i j) = _
  rw [hu i hi j,Matrix.one_apply,Matrix.one_apply]
  split <;> simp

theorem Tail.weaken {s : ℕ} (hu : Tail r u) (e : r ≤ s) : Tail s u :=
  fun i h => hu _ (e.trans h)

theorem det_replace (i : Fin n) (x : Fin n → A) : ((1 : MatA A n).updateRow i x).det = x i := by
  have e : ∑ j, x j • (1 : MatA A n) j = x := by
    ext1 k
    simp [Finset.sum_apply,Matrix.one_apply]
  simpa only [e,det_one,smul_eq_mul,mul_one] using det_updateRow_sum (1 : MatA A n) i x

theorem row_exists {p : Fin n} (hp : p.val < r) (x : Fin n → F)
    (a : Fin n) (ha : a.val < r) (hx : x a ≠ 0) :
    ∃ b : Gr F n, Tail r b ∧ ∀ j, b.val p j = x j := by
  classical
  let M := (1 : MatA F n).updateRow a x
  let e := Equiv.swap p a
  have h : (M.submatrix e id).det ≠ 0 := by
    rw [det_permute]
    exact mul_ne_zero ((Equiv.Perm.sign e).isUnit.map (Int.castRingHom F)).ne_zero
      ((det_replace a x).trans_ne hx)
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ h,fun i hi j => ?_,fun j => ?_⟩
  · change M (e i) j = _
    rw [show e i = i from Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    simp [M,show i ≠ a by omega]
  change M (e p) j = _
  simp [M,e]

theorem tail_conjugate (hu : u ∈ UC A n r) (hv : Tail r v) :
    (v*u*v⁻¹).val = 1+v.val*(u.val-1) := by
  have h : (u.val-1)*v.inv = (u.val-1) := by
    ext i j
    conv_rhs => rw [← Matrix.mul_one (u.val-1)]
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply sum_congr rfl
    intro k _
    by_cases e : k.val < r
    · rw [Matrix.sub_apply,hu.2 k e i,sub_self,zero_mul,zero_mul]
    rw [show v.inv k j = (1 : MatA A n) k j from hv.inv _ (by omega) j]
  rw [Units.val_mul,Units.val_mul,show (v⁻¹).val = v.inv from rfl]
  conv_rhs => rw [← h,← mul_assoc,mul_sub,Matrix.mul_one,sub_mul,v.val_inv,add_sub_cancel]

theorem tail_uc (hu : u ∈ UC A n r) (hv : Tail r v) : v*u*v⁻¹ ∈ UC A n r := by
  have early (j : Fin n) (hj : j.val < r) (i) :
      (v*u*v⁻¹).val i j = (1 : MatA A n) i j := by
    rw [tail_conjugate hu hv,Matrix.add_apply,Matrix.mul_apply]
    simp only [Matrix.sub_apply,hu.2 j hj,sub_self,mul_zero,sum_const_zero,add_zero]
  have late (i : Fin n) (hi : r ≤ i.val) (j) : (v*u*v⁻¹).val i j = u.val i j := by
    rw [tail_conjugate hu hv,Matrix.add_apply,hv.apply _ i hi,Matrix.sub_apply,add_sub_cancel]
  refine ⟨⟨fun i => ?_,fun i j hij => ?_⟩,early⟩
  · rcases lt_or_ge i.val r with h|h
    · rw [early _ h,one_apply_eq]
    rw [late _ h,hu.1.1]
  rcases lt_or_ge i.val r with h|h
  · rw [early _ (by omega),one_apply_ne hij.ne']
  rw [late _ h,hu.1.2 _ _ hij]

theorem tail_normal (hv : Tail r v) (u : Gr A n) :
    v*u*v⁻¹ ∈ UC A n r ↔ u ∈ UC A n r := by
  refine ⟨fun h => ?_,fun h => tail_uc h hv⟩
  convert tail_uc h hv.inv using 1
  group

theorem phase_tail (hu : u ∈ UC A n (r+1)) (hv : Tail r v) (ψ : AddChar A ℂ) :
    phase ψ (v*u*v⁻¹) = phase ψ u := by
  apply prod_congr rfl
  intro i _
  by_cases h : (hi i).val < r+1
  · rw [(tail_uc hu (hv.weaken (Nat.le_succ r))).2 (hi i) h,hu.2 _ h]
  have he : r ≤ (lo i).val := by unfold hi at h;unfold lo;simp at *;omega
  rw [tail_conjugate (UC.le (Nat.le_succ r) hu) hv,Matrix.add_apply,hv.apply _ _ he,
    Matrix.sub_apply,add_sub_cancel]

theorem coeff_tail {f : Gr A n → ℂ} (hf : Cuspidal O δ f) (h : Rational δ ψ d O)
    (L : Lattice O δ) (g : Gr A n) (M : UMean A n (r+1))
    (hv : Tail r v) (hq : v ∈ Rat δ n) :
    coeff M ψ f (v*g) = coeff M ψ f g := by
  let N := M.conj v (tail_normal (hv.weaken (Nat.le_succ r)))
  rw [coeff_unique hf.invariant hf.smooth h L (v*g) M N]
  change M.ev (fun x => integrand ψ f (v*g) (v*x*v⁻¹)) = M.ev (integrand ψ f g)
  apply M.supp
  intro x hx
  unfold integrand
  rw [phase_tail hx hv,show v*x*v⁻¹*(v*g) = v*(x*g) by group,hf.invariant _ hq]

end
end GlobalGL

namespace GlobalGL
noncomputable section
open Matrix hiding mul_inv_rev inv_inj
open AdelicHN Finset
variable {A F : Type} [CommRing A] [Field F] {O : Subring A} {δ : F →+* A}
  {n r : ℕ} {u v : Gr A n} {d : Aˣ} {ψ : AddChar A ℂ}


def extra (hr : r < n) (u : Gr A n) (i : Fin r) := u.val (pre hr i) (slot hr)

theorem extra_col (hr : r < n) (x : Fin r → A) : extra hr (col hr x) = x :=
  funext (extract_col hr x)

theorem extra_add (hr : r < n) (hu : u ∈ UC A n r) (hv : v ∈ UC A n r) :
    extra hr (u*v) = extra hr u + extra hr v := funext (extract_add hr hu hv)

theorem extra_late (hr : r < n) (hu : u ∈ UC A n (r+1)) : extra hr u = 0 := by
  funext i
  exact (hu.2 (slot hr) (Nat.lt_succ_self r) _).trans
    (one_apply_ne (show pre hr i ≠ slot hr by intro e;exact i.isLt.ne (congrArg Fin.val e)))

def latePhase (ψ : AddChar A ℂ) (r : ℕ) (u : Gr A n) :=
  ∏ i : Fin (n-1), if r ≤ i.val then ψ (u.val (lo i) (hi i)) else 1

theorem late_mul (ψ : AddChar A ℂ) (r : ℕ) (hu : Upper u) (hv : Upper v) :
    latePhase ψ r (u*v) = latePhase ψ r u * latePhase ψ r v := by
  unfold latePhase
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  split
  · rw [upper_simple hu hv _ _ rfl,ψ.map_add_eq_mul]
  rw [one_mul]

theorem late_full (ψ : AddChar A ℂ) (hu : u ∈ UC A n (r+1)) :
    latePhase ψ r u = phase ψ u := by
  apply prod_congr rfl
  intro i _
  split
  · rfl
  next h =>
    rw [hu.2 (hi i) (by unfold hi;simp;omega),one_apply_ne (show lo i ≠ hi i by
      intro he;exact (Nat.lt_succ_self i.val).ne (congrArg Fin.val he)),ψ.map_zero_eq_one]

theorem late_radical (ψ : AddChar A ℂ) (hu : u ∈ radical A n r) : latePhase ψ r u = 1 := by
  rw [radical_eq] at hu
  obtain ⟨X,hx,rfl⟩ := hu
  apply prod_eq_one
  intro i _
  split
  next he =>
    change ψ ((1+X) (lo i) (hi i)) = 1
    rw [Matrix.add_apply,hx _ _ (fun t => (not_lt_of_ge he) t.1),add_zero,
      one_apply_ne (show lo i ≠ hi i by intro e;exact (Nat.lt_succ_self i.val).ne (congrArg Fin.val e)),
      ψ.map_zero_eq_one]
  rfl

theorem late_level (h : Rational δ ψ d O) (hu : u ∈ level O n d) (r : ℕ) :
    latePhase ψ r u = 1 := by
  apply prod_eq_one
  intro i _
  split
  · have a := hu.2 (lo i) (hi i)
    rw [Matrix.sub_apply,one_apply_ne (show lo i ≠ hi i by intro e;exact (Nat.lt_succ_self i.val).ne (congrArg Fin.val e)),sub_zero] at a
    exact h.ball _ a
  rfl

theorem late_zero {f : Gr A n → ℂ} (hf : Cuspidal O δ f) (h : Rational δ ψ d O)
    (L : Lattice O δ) (g : Gr A n) (hr : r < n) (h₁ : 1 ≤ r) (M : UMean A n r)
    (P : RMean A n r) :
    M.ev (fun x => f (x*g)*star (latePhase ψ r x)) = 0 := by
  let N : UMean A n r := P.refineMean M (fun _ _ hx hy => (UC A n r).mul_mem (radical_uc hx) hy)
  obtain ⟨a,ha⟩ := hf.smooth.translate L g
  obtain ⟨b,hb,hb'⟩ := L.meet a d
  let t := fun x => f (x*g)*star (latePhase ψ r x)
  have hu : M.ev t = N.ev t := by
    apply mean_unique L M N t _ b
    · intro x hx y hy
      have e : f (x*y*g) = f (x*g) := ha x y (level_mono hb hy.2)
      simp only [t,e,late_mul ψ r hx.1 hy.1.1,late_level h (level_mono hb' hy.2),mul_one]
    intro a ha' x hx
    have e : latePhase ψ r a = 1 := by
      obtain ⟨m,hm⟩ := ha'.2
      rw [← hm]
      apply prod_eq_one
      intro i _
      split
      · exact h.left (m.val (lo i) (hi i))
      rfl
    simp only [t,mul_assoc,hf.invariant a ha'.2,late_mul ψ r ha'.1.1 hx.1,e,one_mul]
  refine hu.trans ?_
  change M.ev (fun y => P.ev (fun x => t (x*y))) = 0
  rw [← M.const 0]
  apply M.supp
  intro y hy
  refine Eq.trans (P.supp _ (star (latePhase ψ r y) • (fun x => f (x*(y*g)))) ?_) ?_
  · intro x hx
    simp only [t,late_mul ψ r (radical_uc hx).1 hy.1,late_radical ψ hx,one_mul,Pi.smul_apply,smul_eq_mul,mul_assoc]
    rw [mul_comm]
  rw [map_smul,hf.zero _ h₁ hr P,smul_zero]

def prev (hr : r < n) (h : 1 ≤ r) : Fin n := ⟨r-1,by omega⟩

theorem phase_col_conj (ψ : AddChar A ℂ) (hr : r < n) (h : 1 ≤ r) (x : Fin r → A)
    (hv : Tail r v) :
    phase ψ (v*col hr x*v⁻¹) = ψ (∑ j, v.val (prev hr h) (pre hr j) * x j) := by
  let i : Fin (n-1) := ⟨r-1,by omega⟩
  have eq : hi i = slot hr := Fin.ext (show r-1+1 = r by omega)
  have mat : (v*col hr x*v⁻¹).val = 1+v.val*colMat hr x := by
    rw [tail_conjugate (col_uc hr x) hv,show (col hr x).val = 1+colMat hr x from rfl,add_sub_cancel_left]
  unfold phase
  rw [prod_eq_single_of_mem i (mem_univ _)]
  · rw [mat,Matrix.add_apply,one_apply_ne (show lo i ≠ hi i by
      intro e;exact (Nat.lt_succ_self i.val).ne (congrArg Fin.val e)),zero_add,eq,Matrix.mul_apply]
    apply congrArg
    symm
    refine Fintype.sum_of_injective (pre hr) (fun a b he => by have hh := congrArg Fin.val he;exact Fin.ext hh) _ _ ?_ ?_
    · intro j hj
      have hj' : ¬j.val < r := fun e => hj ⟨⟨j.val,e⟩,rfl⟩
      simp [colMat,slot,hj']
    intro j
    have he : colMat hr x (pre hr j) (slot hr) = x j := by simp [colMat,pre,slot,j.isLt]
    rw [he]
    rfl
  intro j _ hj
  have hj' : (hi j).val ≠ r := by
    intro e
    apply hj;apply Fin.ext;change j.val+1 = r at e;change j.val = r-1;omega
  rw [mat,Matrix.add_apply,one_apply_ne (show lo j ≠ hi j by
    intro e;exact (Nat.lt_succ_self j.val).ne (congrArg Fin.val e)),Matrix.mul_apply]
  simp [colMat,hj',ψ.map_zero_eq_one]

theorem realize_vector (δ : F →+* A) (hr : r < n) (h : 1 ≤ r) (z : Fin r → F) (hz : z ≠ 0) :
    ∃ v : Gr A n, Tail r v ∧ v ∈ Rat δ n ∧ ∀ i, v.val (prev hr h) (pre hr i) = δ (z i) := by
  obtain ⟨i,hi'⟩ := Function.ne_iff.mp hz
  let x := fun j : Fin n => if hj : j.val < r then z ⟨j.val,hj⟩ else 0
  have hx (i) : x (pre hr i) = z i := by simp [x,pre,i.isLt]
  obtain ⟨v,hv,he⟩ := row_exists (p := prev hr h) (show r-1 < r by omega) x (pre hr i)
    i.isLt ((hx i).trans_ne hi')
  exact ⟨_,hv.map δ,⟨v,rfl⟩,fun j => congrArg δ ((he _).trans (hx j))⟩
end
end GlobalGL

namespace GlobalGL
noncomputable section
open Matrix hiding mul_inv_rev inv_inj
open AdelicHN Finset
variable {A F : Type} [CommRing A] [Field F] {O : Subring A} {δ : F →+* A}
  {n r : ℕ} {u v : Gr A n} {d : Aˣ} {ψ : AddChar A ℂ}

variable {f : Gr A n → ℂ}

theorem fourier_step [Infinite F] (L : Lattice O δ) (hf : Cuspidal O δ f)
    (h : Rational δ ψ d O) (hn : ψ ≠ 0)
    (hr : r < n) (h₁ : 1 ≤ r) (M : UMean A n (r+1)) (N : UMean A n r)
    (P : RMean A n r) (C : Mean (Gr A n) (fun g => ∃ x, col hr x = g))
    (g : Gr A n) (hg : coeff M ψ f g ≠ 0) :
    ∃ v : Gr A n, Tail r v ∧ coeff N ψ f (v*g) ≠ 0 := by
  classical
  let t := fun x : Fin r → A => coeff M ψ f (col hr x*g)
  have h0 : t 0 ≠ 0 := by unfold t;rw [col_zero,one_mul];exact hg
  let D := C.ev.comp (LinearMap.funLeft ℂ ℂ (extra hr))
  have di (a : (Fin r → A) → ℂ) (x) : D (fun y => a (y+x)) = D a := by
    change C.ev (fun u => a (extra hr u+x)) = C.ev (fun u => a (extra hr u))
    rw [← C.right (fun u => a (extra hr u)) (col hr x) ⟨x,rfl⟩]
    apply C.supp
    rintro _ ⟨y,rfl⟩
    rw [← col_add,extra_col,extra_col]
  obtain ⟨b,hb⟩ := hf.smooth.translate L g
  obtain ⟨e,he,he'⟩ := L.integral b
  have hp (x y : Fin r → A) (hxy : ∀ i, x i - y i ∈ period O δ e) : t x = t y := by
    choose a ha using fun i => peq.mp (QuotientAddGroup.eq_iff_sub_mem.mpr (hxy i))
    let z := fun i => δ (a i)
    have hz : Tail r (col (A := A) hr z) := by
      intro i hi j
      rw [col_apply,col_block hr z _ _ (by omega),add_zero]
    have rat : col hr z ∈ Rat δ n := ⟨_,col_map δ hr a⟩
    let c := col hr (x-y-z)
    have hc : c ∈ level O n b := level_mono he' (col_deep hr he _ ha)
    have eq : col hr x = col hr z * (col hr y*c) := by
      unfold c;rw [← col_add,← col_add,show z+(y+(x-y-z)) = x by abel]
    unfold t
    rw [eq,mul_assoc,coeff_tail hf h L _ M hz rat]
    change M.ev (integrand ψ f (col hr y*c*g)) = M.ev (integrand ψ f (col hr y*g))
    apply M.supp
    intro u _
    have a : f (u*col hr y*c*g) = f (u*col hr y*g) := hb _ c hc
    unfold integrand
    rw [← mul_assoc,← mul_assoc,a,← mul_assoc]
  obtain ⟨z,hz⟩ := L.full_fourier hn h e t h0 hp D C.norm di
  let J : UMean A n r := M.join C
    (by rintro x _ hx ⟨y,rfl⟩;exact (UC A n r).mul_mem (UC.le (Nat.le_succ r) hx) (col_uc hr _))
    (by intro x hx;obtain ⟨u,hu,y,eq⟩ := col_split hr hx;exact ⟨u,_,hu,⟨y,rfl⟩,eq⟩)
    (by rintro x _ hx ⟨y,rfl⟩;exact col_norm hr hx y)
  let χ := fun x : Fin r → A => ψ (∑ i, δ (z i) * x i)
  have main : J.ev (fun u => f (u*g)*star (latePhase ψ r u * χ (extra hr u))) ≠ 0 := by
    apply Ne.symm
    refine Ne.trans_eq (Ne.symm hz) ?_
    change C.ev (fun a => t (extra hr a)*star (χ (extra hr a))) =
      C.ev (fun a => M.ev (fun x => f (x*a*g)*star (latePhase ψ r (x*a) * χ (extra hr (x*a)))))
    apply C.supp
    rintro _ ⟨y,rfl⟩
    rw [extra_col,mul_comm,← smul_eq_mul]
    change star (χ y) • M.ev (integrand ψ f (col hr y*g)) = _
    rw [← map_smul]
    apply M.supp
    intro x hx
    have hc : col hr y ∈ radical A n r := by rw [radical_eq];exact ⟨_,col_block hr y,rfl⟩
    rw [late_mul ψ r hx.1 (col_uc hr y).1,late_full ψ hx,late_radical ψ hc,mul_one,
      extra_add hr (UC.le (Nat.le_succ r) hx) (col_uc _ _),extra_late hr hx,zero_add,extra_col,
      star_mul,Pi.smul_apply,smul_eq_mul,integrand,mul_assoc x]
    ring
  have nz : z ≠ 0 := by
    intro ez
    have eχ (x) : χ x = 1 := by simp [χ,ez,ψ.map_zero_eq_one]
    simp only [eχ,mul_one] at main
    exact main (late_zero hf h L g hr h₁ J P)
  obtain ⟨v,hv,hq,hzv⟩ := realize_vector δ hr h₁ z nz
  let Q := J.conj v (tail_normal hv)
  refine ⟨v,hv,?_⟩
  rw [coeff_unique hf.invariant hf.smooth h L (v*g) N Q]
  change J.ev (fun x => integrand ψ f (v*g) (v*x*v⁻¹)) ≠ 0
  refine Ne.symm (Ne.trans_eq (Ne.symm main) (J.supp _ _ ?_))
  intro x hx
  unfold integrand
  rw [show v*x*v⁻¹*(v*g) = v*(x*g) by group,hf.invariant _ hq]
  obtain ⟨u,hu,y,rfl⟩ := col_split hr hx
  have hc : col hr y ∈ radical A n r := by rw [radical_eq];exact ⟨_,col_block hr y,rfl⟩
  rw [show v*(u*col hr y)*v⁻¹ = (v*u*v⁻¹)*(v*col hr y*v⁻¹) by group,
    phase_mul ψ (tail_uc hu (hv.weaken (Nat.le_succ r))).1 (tail_uc (col_uc hr y) hv).1,
    phase_tail hu hv,phase_col_conj ψ hr h₁ _ hv,late_mul ψ r hu.1 (col_uc hr y).1,
    late_full ψ hu,late_radical ψ hc,mul_one,extra_add hr (UC.le (Nat.le_succ r) hu) (col_uc _ _),
    extra_late hr hu,zero_add,extra_col]
  simp only [hzv,χ]

theorem one_full : UC A n 1 = UC A n 0 := by
  refine le_antisymm (UC.le (Nat.zero_le _)) (fun x hx => ⟨hx.1,fun j hj i => ?_⟩)
  by_cases e : i = j
  · subst j;rw [hx.1.1,one_apply_eq]
  rw [hx.1.2 _ _ (by omega),one_apply_ne e]

theorem detection [Infinite F] (k : Type) [Field k] [Fintype k] [Module k A]
    (hn : 1 ≤ n) (L : Lattice O δ) (hf : Cuspidal O δ f)
    (h : Rational δ ψ d O) (hψ : ψ ≠ 0) (M : UMean A n 0) (g : Gr A n) (hg : f g ≠ 0) :
    ∃ v : Gr A n, Tail (n-1) v ∧ coeff M ψ f (v*g) ≠ 0 := by
  have step (r : ℕ) (hr : r ≤ n) (hr' : 1 ≤ r) (N : UMean A n r) :
      ∃ v : Gr A n, Tail (n-1) v ∧ coeff N ψ f (v*g) ≠ 0 := by
    induction hr using Nat.decreasingInduction with
    | self =>
      refine ⟨1,fun _ _ _ => rfl,?_⟩
      rw [one_mul]
      change N.ev (integrand ψ f g) ≠ 0
      apply Ne.symm
      refine Ne.trans_eq (Ne.symm hg) ((N.const (f g)).symm.trans (N.supp _ _ ?_))
      intro x hx
      have hx' : x ∈ UC A n n := hx
      rw [UC.bot le_rfl] at hx'
      simp only [show x = 1 from hx',integrand,one_mul,phase_one,star_one,mul_one]
    | of_succ r hr ih =>
      obtain ⟨D⟩ := tower_mean (A := A) (r := r+1) (n := n) k
      obtain ⟨P⟩ := radical_mean (A := A) (r := r) (n := n) k
      obtain ⟨C⟩ := Mean.abelian k (col (A := A) hr) (col_add hr)
      obtain ⟨v,hv,he⟩ := ih (by omega) D
      obtain ⟨a,ha,ha'⟩ := fourier_step L hf h hψ hr hr' D N P C (v*g) he
      exact ⟨a*v,(ha.weaken (by omega)).mul hv,by rw [mul_assoc];exact ha'⟩
  let N : UMean A n 1 := M.replace fun x => by rw [one_full]
  exact step 1 hn le_rfl N

theorem injective_coeff [Infinite F] (k : Type) [Field k] [Fintype k] [Module k A]
    (hn : 1 ≤ n) (L : Lattice O δ) (h : Rational δ ψ d O) (hψ : ψ ≠ 0)
    (M : UMean A n 0) {f' : Gr A n → ℂ} (hf : Cuspidal O δ f) (hf' : Cuspidal O δ f')
    (he : coeff M ψ f = coeff M ψ f') : f = f' := by
  funext g
  by_contra ne
  obtain ⟨v,_,hh⟩ := detection k hn L (hf.sub hf' L) h hψ M g (sub_ne_zero.mpr ne)
  rw [map_sub,he,sub_self] at hh
  exact hh rfl

end
end GlobalGL

namespace GlobalGL
noncomputable section
open AdelicHN IsDedekindDomain WithZero Filter
open Matrix hiding mul_inv_rev inv_inj
variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F] {n : ℕ}


theorem vtube {A K : Type} [CommRing A] [Field K] (v : Valuation K ℤᵐ⁰)
    (p : A →+* K) (d : Aˣ) (x : A) :
    v (p (d.inv*x)) ≤ 1 ↔ v (p x) ≤ v (p d.val) := by
  constructor
  · intro h
    have hh := mul_le_of_le_one_right (show 0 ≤ v (p d.val) from zero_le) h
    rwa [← map_mul,← map_mul,← mul_assoc,d.val_inv,one_mul] at hh
  intro h
  rw [map_mul,map_mul]
  apply le_trans (mul_le_mul_of_nonneg_left h zero_le)
  rw [← map_mul,← map_mul,d.inv_val,map_one,map_one]

theorem tube_places (d : (Adele R S F)ˣ) (x : Adele R S F) :
    x ∈ Tube (integers R S F) d ↔
      (∀ v, Valued.v (placeFin v x) ≤ Valued.v (placeFin v d.val)) ∧
      (∀ v, Valued.v (placeInf v x) ≤ Valued.v (placeInf v d.val)) := by
  change d.inv*x ∈ integers R S F ↔ _
  simp only [mem_integers,vtube]

def IsOpenGroup (K : Subgroup (Gr (Adele R S F) n)) :=
  K ≤ compactGroup (integers R S F) n ∧ ∃ (T : Finset (HeightOneSpectrum R)) (m : ℕ), 1 ≤ m ∧
  ∀ g ∈ compactGroup (integers R S F) n,
    (∀ v ∈ T, ∀ i j, Valued.v (placeFin v ((g.val-1) i j)) ≤ exp (-(m : ℤ))) →
    (∀ w, ∀ i j, Valued.v (placeInf w ((g.val-1) i j)) ≤ exp (-(m : ℤ))) → g ∈ K

theorem open_iff [Finite (HeightOneSpectrum S)] (K : Subgroup (Gr (Adele R S F) n)) :
    IsOpenGroup K ↔ Regular (integers R S F) K := by
  classical
  constructor
  · rintro ⟨hk,T,m,_,h⟩
    choose x hx using fun p : HeightOneSpectrum R =>
      HeightOneSpectrum.valuedAdicCompletion_surjective F p (if p ∈ T then exp (-(m : ℤ)) else 1)
    choose y hy using fun p : HeightOneSpectrum S =>
      HeightOneSpectrum.valuedAdicCompletion_surjective F p (exp (-(m : ℤ)))
    have cf : ∀ᶠ p in cofinite, Valued.v (x p) = 1 := by
      filter_upwards [T.finite_toSet.compl_mem_cofinite] with p hp
      rw [hx,ite_eq_right (show p ∉ T from hp)]
    obtain ⟨u,hu,hu'⟩ := make_unit x y
      (fun p => Valued.v.ne_zero_iff.mp (by rw [hx];split <;> simp [exp_ne_zero]))
      (fun p => Valued.v.ne_zero_iff.mp (by rw [hy];exact exp_ne_zero)) cf
    refine ⟨hk,u,fun g hg => h g hg.1 (fun v hv i j => ?_) (fun w i j => ?_)⟩
    · have e : Valued.v (placeFin v u.val) = exp (-(m : ℤ)) :=
        (congrArg Valued.v (hu v)).trans ((hx v).trans (ite_eq_left hv))
      exact ((tube_places u _ |>.mp (hg.2 i j)).1 v).trans e.le
    have e : Valued.v (placeInf w u.val) = exp (-(m : ℤ)) := (congrArg Valued.v (hu' w)).trans (hy w)
    exact ((tube_places u _ |>.mp (hg.2 i j)).2 w).trans e.le
  rintro ⟨hk,u,hu⟩
  obtain ⟨hf,hi,hc⟩ := (ad_unit_test _).mp u.isUnit
  let T := (show Set.Finite {p | ¬ Valued.v (placeFin p u.val) = 1} from hc).toFinset
  let f := fun p => (-WithZero.log (Valued.v (placeFin p u.val))).toNat
  let i := fun p => (-WithZero.log (Valued.v (placeInf p u.val))).toNat
  let _ := Fintype.ofFinite (HeightOneSpectrum S)
  let m := T.sup f + Finset.univ.sup i + 1
  refine ⟨hk,T,m,by unfold m;omega,fun g hg h h' => hu ⟨hg,fun a b => ?_⟩⟩
  apply (tube_places u _).mpr
  constructor
  · intro p
    by_cases e : p ∈ T
    · have hle := Finset.le_sup (f := f) e
      apply (h p e a b).trans
      have he := Valued.v.ne_zero_iff.mpr (hf p)
      conv_rhs => rw [← exp_log he]
      apply exp_le_exp.mpr
      unfold m; unfold f at hle ⊢;omega
    have hp : Valued.v (placeFin p u.val) = 1 := by simpa [T] using e
    rw [hp]
    exact (mem_integers _).mp ((integers R S F).sub_mem (((mem_compact _ _).mp hg).1 a b)
      (clean_one (integers R S F) a b)) |>.1 p
  intro p
  have hle := Finset.le_sup (f := i) (Finset.mem_univ p)
  apply (h' p a b).trans
  have he := Valued.v.ne_zero_iff.mpr (hi p)
  conv_rhs => rw [← exp_log he]
  apply exp_le_exp.mpr
  unfold m; unfold i at hle ⊢;omega

def OpenAt (K : Subgroup (Gr (Adele R S F) n)) :=
  K ≤ compactGroup (integers R S F) n ∧ ∃ (T : Finset (HeightOneSpectrum R)) (m : ℕ), 1 ≤ m ∧
  ∀ g ∈ compactGroup (integers R S F) n,
    (∀ v ∈ T, ∀ i j : Fin n, Valued.v ((g.val i j).1 v - (if i = j then 1 else 0)) ≤ exp (-(m : ℤ))) →
    (∀ w : HeightOneSpectrum S, ∀ i j : Fin n, Valued.v ((g.val i j).2 w - (if i = j then 1 else 0)) ≤ exp (-(m : ℤ))) → g ∈ K

theorem gl_map_identity {X Y : Type} [CommRing X] [CommRing Y] (p : X →+* Y) (i j : Fin n) :
    p ((1 : MatA X n) i j) = (1 : MatA Y n) i j := by
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

theorem open_at_iff [Finite (HeightOneSpectrum S)] (K : Subgroup (Gr (Adele R S F) n)) :
    OpenAt K ↔ Regular (integers R S F) K := by
  rw [← open_iff]
  unfold IsOpenGroup
  simp only [Matrix.sub_apply,map_sub,gl_map_identity]
  simp only [Matrix.one_apply]
  exact Iff.rfl

end
end GlobalGL

namespace GlobalGL
noncomputable section
open Matrix hiding mul_inv_rev inv_inj
open AdelicHN Finset
variable {A F : Type} [CommRing A] [Field F] {O : Subring A} {δ : F →+* A}
  {n r : ℕ} {u v : Gr A n} {d : Aˣ} {ψ : AddChar A ℂ}


def Annihilates (O : Subring A) (ψ : AddChar A ℂ) (x : A) :=
  ∀ y ∈ O, ψ (x*y) = 1

theorem annihilator_bound (L : Lattice O δ) (h : Rational δ ψ d O) (hne : ψ ≠ 0) :
    ∃ b : Aˣ, ∀ x, Annihilates O ψ x → x ∈ Tube O b := by
  classical
  obtain ⟨a,ha,he⟩ := L.clear (d.inv*L.cover.val)
  let X := {z : F // Rational δ (ψ.mulShift (δ z)) a O}
  let _ := L.finitePQ a
  let _ := Fintype.ofFinite (PQ O δ a)
  choose φ hφ using fun z : X => z.property.factor
  have fin : Finite X := by
    apply Finite.of_injective φ
    intro i j e
    apply Subtype.ext
    apply shift_injective (δ := δ) ψ hne
    ext1 x
    simp only [← hφ i x,← hφ j x,e]
  obtain ⟨b,hb,hz⟩ := L.clear_many (fun z : X => δ z.val)
  obtain ⟨c,hc,hw⟩ := L.clear L.cover.val
  refine ⟨(b*c)⁻¹,fun x hx => ?_⟩
  obtain ⟨z,y,hy,ey⟩ := (show ∃ z, ∃ y ∈ O, x-δ z = L.cover.val*y by
    obtain ⟨z,hz⟩ := L.approx x;exact ⟨z,tub.mp hz⟩)
  have e : x = δ z + L.cover.val*y := by rw [← ey,add_sub_cancel]
  have hr : Rational δ (ψ.mulShift (δ z)) a O := by
    refine ⟨fun w => ?_,fun u hu => ?_⟩
    · rw [AddChar.mulShift_apply,← map_mul,h.left]
    obtain ⟨s,hs,rfl⟩ := tub.mp hu
    have f := hx _ (O.mul_mem ha hs)
    rw [e,add_mul,ψ.map_add_eq_mul] at f
    have hg : L.cover.val*y*(a.val*s) ∈ Tube O d := by
      change d.inv*(L.cover.val*y*(a.val*s)) ∈ O
      rw [show d.inv*(L.cover.val*y*(a.val*s)) = a.val*(d.inv*L.cover.val)*(y*s) by ring]
      exact O.mul_mem he (O.mul_mem hy hs)
    rw [h.ball _ hg,mul_one] at f
    exact f
  change b.val*c.val*x ∈ O
  rw [e,show b.val*c.val*(δ z+L.cover.val*y) = c.val*(b.val*δ z)+b.val*((c.val*L.cover.val)*y) by ring]
  exact O.add_mem (O.mul_mem hc (hz ⟨z,hr⟩)) (O.mul_mem hb (O.mul_mem hw hy))

structure Cut (O : Subring A) (e : A) : Prop where
  ne : e ≠ 0
  idem : e*e = e
  integral : e ∈ O
  proper : ∀ b : Aˣ, ∃ x : A, e*x = 0 ∧ x ∉ Tube O b
  small : ∃ b : Aˣ, b.val ∈ O ∧ ∀ x ∈ Tube O b, e*x = x → IsUnit (1+x) ∧ 1+x ≠ 0 ∧
    ∀ u : Aˣ, u.val = 1+x → u.inv ∈ O

theorem Cut.approx [Infinite F] {e : A} (he : Cut O e) (L : Lattice O δ) (h : Rational δ ψ d O)
    (hne : ψ ≠ 0) (c : Aˣ) (x : A) : ∃ a : F, e*(δ a-x) ∈ Tube O c := by
  classical
  let X := PQ O δ c
  let Y : AddSubgroup X := (AddMonoidHom.ker (AddMonoidHom.mulLeft e)).map (QuotientAddGroup.mk' _)
  let _ := L.finitePQ c
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite (X ⧸ Y)
  by_cases hz : ((x : X) : X ⧸ Y) = 0
  · obtain ⟨u,hu,hu'⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
    obtain ⟨a,ha⟩ := peq.mp (show (x : X) = (u : X) from hu'.symm)
    refine ⟨a,?_⟩
    have hh := (Tube O c).neg_mem (tube_mul he.integral ha)
    rw [mul_sub,mul_sub,show e*u = 0 from hu,sub_zero,neg_sub,← mul_sub] at hh
    exact hh
  obtain ⟨χ,hχ⟩ := AddChar.exists_apply_ne_zero.mpr hz
  let p := (QuotientAddGroup.mk' Y).comp (QuotientAddGroup.mk' (period O δ c))
  let φ := χ.compAddMonoidHom p
  have aux (y : A) (hy : y ∈ period O δ c) : φ y = 1 := by
    change χ ((y : X) : X ⧸ Y) = 1
    rw [(QuotientAddGroup.eq_zero_iff _).mpr hy]
    exact χ.map_zero_eq_one
  have hφ : Rational δ φ c O := ⟨fun a => aux _ ((show δ.toAddMonoidHom.range ≤ period O δ c from
    le_sup_left) (show δ a ∈ δ.toAddMonoidHom.range from ⟨a,rfl⟩)),
    fun y hy => aux _ ((show Tube O c ≤ period O δ c from le_sup_right) hy)⟩
  obtain ⟨z,ez⟩ := L.line hne h hφ
  have hne' : φ ≠ 0 := AddChar.ne_zero_iff.mpr ⟨x,hχ⟩
  have hn : z ≠ 0 := by intro h0;rw [h0,map_zero,AddChar.mulShift_zero] at ez;exact hne' ez
  obtain ⟨w,hw⟩ := (isUnit_iff_ne_zero.mpr hn).map δ
  obtain ⟨b,hb⟩ := annihilator_bound L h hne
  obtain ⟨y,hy,hny⟩ := he.proper (w⁻¹*b)
  apply False.elim
  apply hny
  have hs : Annihilates O ψ (δ z*y) := by
    intro u _
    rw [mul_assoc,← AddChar.mulShift_apply,← ez]
    change χ ((↑(y*u) : X) : X ⧸ Y) = 1
    rw [(QuotientAddGroup.eq_zero_iff _).mpr (show (↑(y*u) : X) ∈ Y from
      ⟨y*u,show e*(y*u) = 0 by rw [← mul_assoc,hy,zero_mul],rfl⟩),χ.map_zero_eq_one]
  change b.inv*w.val*y ∈ O
  rw [hw,mul_assoc]
  exact hb _ hs

end
end GlobalGL

namespace GlobalGL
noncomputable section
open Matrix hiding mul_inv_rev inv_inj
open AdelicHN Finset
variable {A F : Type} [CommRing A] [Field F] {O : Subring A} {δ : F →+* A}
  {n r : ℕ} {u v : Gr A n} {d : Aˣ} {ψ : AddChar A ℂ}

variable {e : A}
def Part (e : A) (r : ℕ) (u : Gr A n) :=
  ∀ i : Fin n, r ≤ i.val → ∀ j, e*u.val i j = e*(1 : MatA A n) i j

theorem Part.act (hu : Part e r u) (X : MatA A n) (i : Fin n)
    (h : r ≤ i.val) (j) : e*(u.val*X) i j = e*X i j := by
  rw [Matrix.mul_apply,Finset.mul_sum]
  simp only [← mul_assoc,hu i h]
  simp only [mul_assoc,← Finset.mul_sum,← Matrix.mul_apply,Matrix.one_mul]

theorem Part.mul (hu : Part e r u) (hv : Part e r v) : Part e r (u*v) :=
  fun i h j => (hu.act _ i h j).trans (hv i h j)

theorem Part.inv (hu : Part e r u) : Part e r u⁻¹ := by
  intro i h j
  have he := hu.act u.inv i h j
  rw [u.val_inv] at he
  exact he.symm

theorem Part.conj_col (hu : Part e r u) (hr : r < n) (x : Fin r → A) (hx : ∀ i, e*x i = x i) :
    (u*col hr x*u⁻¹).val = 1 + u.val*colMat hr x := by
  have eq : colMat hr x*u.inv = colMat hr x := by
    ext i j
    conv_rhs => rw [← Matrix.mul_one (colMat hr x)]
    rw [Matrix.mul_apply,Matrix.mul_apply]
    refine sum_congr rfl (fun k _ => ?_)
    simp only [colMat,of_apply]
    split_ifs with a b
    · rw [← hx ⟨i.val,b⟩,mul_comm e, mul_assoc,show e*u.inv k j = e*(1 : MatA A n) k j from hu.inv k a.ge j,
         ← mul_assoc,mul_comm (x _)]
    all_goals simp
  change u.val*(1+colMat hr x)*u.inv = _
  rw [mul_add,Matrix.mul_one,add_mul,u.val_inv,mul_assoc,eq]

theorem Part.upper (hu : Part e r u) (hr : r < n) (x : Fin r → A) (hx : ∀ i, e*x i = x i) :
    Upper (u*col hr x*u⁻¹) := by
  have h : Block r (u.val*colMat hr x) := by
    intro i j hij
    by_cases h : j.val < r
    · rw [Matrix.mul_apply]
      exact sum_eq_zero fun k _ => by rw [col_block hr x k j (by omega),mul_zero]
    have he : e • colMat hr x = colMat hr x := by
      ext i j
      simp only [Matrix.smul_apply,smul_eq_mul,colMat,of_apply]
      split_ifs <;> simp [hx]
    have ht := hu.act (colMat hr x) i (by omega) j
    have ht' : e • (u.val*colMat hr x) = u.val*colMat hr x := by rw [← Matrix.mul_smul,he]
    rw [← ht',Matrix.smul_apply,smul_eq_mul,ht,col_block hr x _ _ hij,mul_zero]
  refine ⟨fun i => ?_,fun i j hij => ?_⟩
  · rw [hu.conj_col hr x hx,Matrix.add_apply,h _ _ (by omega),add_zero,one_apply_eq]
  rw [hu.conj_col hr x hx,Matrix.add_apply,h _ _ (by omega),add_zero,one_apply_ne hij.ne']

theorem Part.phase (hu : Part e r u) (hr : r < n) (h : 1 ≤ r)
    (x : Fin r → A) (hx : ∀ i, e*x i = x i) (ψ : AddChar A ℂ) :
    GlobalGL.phase ψ (u*col hr x*u⁻¹) = ψ (∑ j, u.val (prev hr h) (pre hr j) * x j) := by
  let i : Fin (n-1) := ⟨r-1,by omega⟩
  have eq : hi i = slot hr := Fin.ext (show r-1+1 = r by omega)
  have mat := hu.conj_col hr x hx
  unfold GlobalGL.phase
  rw [prod_eq_single_of_mem i (mem_univ _)]
  · rw [mat,Matrix.add_apply,one_apply_ne (show lo i ≠ hi i by
      intro e;exact (Nat.lt_succ_self i.val).ne (congrArg Fin.val e)),zero_add,eq,Matrix.mul_apply]
    apply congrArg
    symm
    refine Fintype.sum_of_injective (pre hr) (fun a b he => by have hh := congrArg Fin.val he;exact Fin.ext hh) _ _ ?_ ?_
    · intro j hj
      have hj' : ¬j.val < r := fun e => hj ⟨⟨j.val,e⟩,rfl⟩
      simp [colMat,slot,hj']
    intro j
    have he : colMat hr x (pre hr j) (slot hr) = x j := by simp [colMat,pre,slot,j.isLt]
    rw [he]
    rfl
  intro j _ hj
  have hj' : (hi j).val ≠ r := by
    intro e
    apply hj;apply Fin.ext;change j.val+1 = r at e;change j.val = r-1;omega
  rw [mat,Matrix.add_apply,one_apply_ne (show lo j ≠ hi j by
    intro e;exact (Nat.lt_succ_self j.val).ne (congrArg Fin.val e)),Matrix.mul_apply]
  simp [colMat,hj',ψ.map_zero_eq_one]

theorem Cut.fix (he : Cut O e) (L : Lattice O δ) (n : ℕ) (d : Aˣ) :
    ∃ b : Aˣ, ∀ (i : Fin n) (x : Fin n → A), (∀ j, x j ∈ Tube O b) → (∀ j, e*x j = x j) →
      ∃ k ∈ level O n d, k.val = (1 : MatA A n).updateRow i (fun j => (1 : MatA A n) i j + x j) := by
  obtain ⟨a,ha,hs⟩ := he.small
  obtain ⟨b,hb,hb'⟩ := L.meet a d
  refine ⟨b,fun i x hx hxe => ?_⟩
  have hxO (j) : x j ∈ O := by
    obtain ⟨u,hu,h⟩ := tub.mp (hb (hx j))
    rw [h];exact O.mul_mem ha hu
  obtain ⟨⟨u,hu⟩,_,hw⟩ := hs _ (hb (hx i)) (hxe i)
  let z := fun j => (⟨x j,hxO j⟩ : O)
  let y := fun j => (1 : MatA O n) i j + z j
  have hi : IsUnit (y i) := by
    let w : O := ⟨u.inv,hw _ hu⟩
    have h : y i*w = 1 := Subtype.ext (show ((y i : O) : A)*u.inv = 1 by
      simp only [y,one_apply_eq,Subring.coe_add,Subring.coe_one,z];rw [← hu,u.val_inv])
    exact ⟨⟨y i,w,h,(mul_comm _ _).trans h⟩,rfl⟩
  let m := (1 : MatA O n).updateRow i y
  let a' : Gr O n := GeneralLinearGroup.mk'' m (by rw [show m.det = y i from det_replace i y];exact hi)
  let k := GeneralLinearGroup.map O.subtype a'
  have hk : k.val = (1 : MatA A n).updateRow i (fun j => (1 : MatA A n) i j + x j) := by
    ext j l
    change O.subtype (m j l) = _
    by_cases h : j = i
    · subst j;simp [m,y,z,Matrix.one_apply,apply_ite]
    simp only [m,updateRow_ne h,gl_map_identity]
  refine ⟨k,⟨⟨a',rfl⟩,?_⟩,hk⟩
  intro j l
  rw [hk,Matrix.sub_apply]
  by_cases h : j = i
  · subst j;rw [updateRow_self,add_sub_cancel_left];exact hb' (hx l)
  rw [updateRow_ne h,sub_self];exact (Tube O d).zero_mem

end
end GlobalGL

namespace GlobalGL
noncomputable section
open Matrix hiding mul_inv_rev inv_inj
open AdelicHN Finset
variable {A F : Type} [CommRing A] [Field F] {O : Subring A} {δ : F →+* A}
  {n r : ℕ} {u v : Gr A n} {d : Aˣ} {ψ : AddChar A ℂ}

variable {e : A} {M : UMean A n 0}

theorem row_match (p : Fin n) {x : Fin n → A} {k : Gr A n}
    (he : e*e = e) (hk : k.val = (1 : MatA A n).updateRow p (fun j => (1 : MatA A n) p j + x j))
    (h : ∀ j, x j = e*(u.val p j - (1 : MatA A n) p j)) (hu : Part e (p.val+1) u) :
    Part e p.val (u*k⁻¹) := by
  intro i hi j
  have eq (l) : e*u.val i l = e*k.val i l := by
    rw [hk]
    by_cases q : i = p
    · subst i
      rw [updateRow_self,h,mul_add,← mul_assoc e e,he,mul_sub,add_sub_cancel]
    rw [updateRow_ne q,hu _ (by omega)]
  rw [Units.val_mul,Matrix.mul_apply,Finset.mul_sum]
  simp only [← mul_assoc,eq]
  simp only [mul_assoc,← Finset.mul_sum,← Matrix.mul_apply,Units.val_inv]
  change e*(k.val*k.inv) i j = _
  rw [k.val_inv]

theorem row_move [Infinite F] (hn : 1 ≤ n) (L : Lattice O δ) (he : Cut O e)
    (h : Rational δ ψ d O) (hψ : ψ ≠ 0) {f : Gr A n → ℂ} (hf : Cuspidal O δ f)
    (g : Gr A n) (hg : f g ≠ 0) :
    ∃ u : Gr A n, Part e (n-1) u ∧ f u ≠ 0 := by
  classical
  let i : Fin n := ⟨n-1,by omega⟩
  obtain ⟨d',hd'⟩ := hf.smooth
  obtain ⟨b,hb⟩ := he.fix L n d'
  obtain ⟨a,ha,ha'⟩ := L.clear_many (fun i : Fin n × Fin n => g.val i.1 i.2)
  choose z hz using fun j => he.approx L h hψ (a*b) (g.inv i j)
  let p := fun j => ∑ l, δ (z l)*g.val l j
  let y := fun j => e*(p j-(1 : MatA A n) i j)
  have hy (j) : y j ∈ Tube O b := by
    unfold y p
    rw [← g.inv_val,Matrix.mul_apply,← Finset.sum_sub_distrib,Finset.mul_sum]
    refine (Tube O b).sum_mem fun l _ => ?_
    rw [← sub_mul,← mul_assoc]
    obtain ⟨t,ht,et⟩ := tub.mp (hz l)
    rw [et]
    exact tub.mpr ⟨_,O.mul_mem (ha' (l,j)) ht,by rw [Units.val_mul];ring⟩
  have es (j) : e*y j = y j := by unfold y;rw [← mul_assoc,he.idem]
  obtain ⟨k,hk,hk'⟩ := hb i y hy es
  have z0 : z ≠ 0 := by
    intro h0
    have he0 : e ≠ 0 := he.ne
    have bad : e • k.val i = (0 : Fin n → A) := by
      ext1 j
      rw [hk',updateRow_self,Pi.smul_apply,smul_eq_mul,mul_add,es]
      simp [y,p,h0]
    have hh := congrArg (fun X : MatA A n => e*X i i) k.val_inv
    change e*(k.val*k.inv) i i = e*(1 : MatA A n) i i at hh
    rw [Matrix.mul_apply,Finset.mul_sum,one_apply_eq,mul_one,Finset.sum_eq_zero] at hh
    · exact he0 hh.symm
    intro l _
    rw [← mul_assoc,show e*k.val i l = 0 from congrFun bad l,zero_mul]
  obtain ⟨l,hl⟩ := Function.ne_iff.mp z0
  obtain ⟨γ,_,hγ⟩ := row_exists (p := i) (r := n) i.isLt z l l.isLt hl
  let t := GeneralLinearGroup.map δ γ
  have eq (j) : (t*g).val i j = p j := by
    rw [Units.val_mul,Matrix.mul_apply]
    exact sum_congr rfl fun l _ => congrArg (fun x => δ x*g.val l j) (hγ l)
  refine ⟨t*g*k⁻¹,row_match i he.idem hk' (fun j => by rw [eq])
    (fun j hj => by change n-1+1 ≤ j.val at hj;omega),?_⟩
  rw [hd' _ _ ((level O n d').inv_mem hk),hf.invariant _ (show t ∈ Rat δ n from ⟨γ,rfl⟩)]
  exact hg

theorem part_detect [Infinite F] (k : Type) [Field k] [Fintype k] [Module k A]
    (hn : 1 ≤ n) (L : Lattice O δ) (he : Cut O e) (h : Rational δ ψ d O)
    (hψ : ψ ≠ 0) {f g : Gr A n → ℂ} (hf : Cuspidal O δ f) (hg : Cuspidal O δ g)
    (hw : ∀ u, Part e (n-1) u → coeff M ψ f u = coeff M ψ g u) : f = g := by
  by_contra ne
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
  have hh := hf.sub hg L
  obtain ⟨u,hu,h'⟩ := row_move hn L he h hψ hh x (sub_ne_zero.mpr hx)
  obtain ⟨v,hv,hv'⟩ := detection k hn L hh h hψ M u h'
  have hv₀ : Part e (n-1) v := fun i hi j => by rw [hv _ hi]
  rw [map_sub,Pi.sub_apply,hw _ (hv₀.mul hu),sub_self] at hv'
  exact hv' rfl
end
end GlobalGL

namespace GlobalGL
noncomputable section
open Matrix hiding mul_inv_rev inv_inj
open AdelicHN Finset
variable {A F : Type} [CommRing A] [Field F] {O : Subring A} {δ : F →+* A}
  {n r : ℕ} {u v : Gr A n} {d : Aˣ} {ψ : AddChar A ℂ}

variable {e : A} {M : UMean A n 0} {f g : Gr A n → ℂ}
theorem Part.kill (he : Cut O e) (hu : Part e r u) (hr : r < n) (h : 1 ≤ r)
    (b : Aˣ) (hb : ∀ j : Fin r,
      e*(u.val (prev hr h) (pre hr j) - (1 : MatA A n) (prev hr h) (pre hr j)) ∈ Tube O b) :
    ∃ a ∈ UC A n 0, Part e r (a*u) ∧ ∀ j,
      e*((a*u).val (prev hr h) j - (1 : MatA A n) (prev hr h) j) ∈ Tube O b := by
  classical
  let p := prev hr h
  have hp : p.val < r := by change r-1 < r;omega
  let X : MatA A n := of fun i j => if i = p ∧ r ≤ j.val then -(e*u.val p j) else 0
  have hx : Block r X := by
    intro i j hij
    simp only [X,of_apply]
    split
    next h => exact False.elim (hij ⟨h.1.symm ▸ hp,h.2⟩)
    rfl
  let a := trans hx
  have ha : a ∈ radical A n r := by rw [radical_eq];exact ⟨_,hx,rfl⟩
  have hv : Part e r a := by
    intro i hi j
    change e*(1+X) i j = _
    rw [Matrix.add_apply,hx _ _ (by omega),add_zero]
  refine ⟨a,UC.le (Nat.zero_le _) (radical_uc ha),hv.mul hu,fun j => ?_⟩
  have hz : e*(X*u.val) p j = e*X p j := by
    conv_rhs => rw [← Matrix.mul_one X]
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum]
    refine sum_congr rfl (fun l _ => ?_)
    by_cases hl : r ≤ l.val
    · rw [mul_left_comm,hu _ hl,mul_left_comm]
    rw [hx p l (by omega),zero_mul,zero_mul]
  change e*(((1+X)*u.val) p j - (1 : MatA A n) p j) ∈ _
  rw [add_mul,Matrix.one_mul,Matrix.add_apply,mul_sub,mul_add,hz]
  by_cases hj : j.val < r
  · rw [hx _ _ (by omega),mul_zero,add_zero,← mul_sub]
    exact hb ⟨j.val,hj⟩
  have h' : X p j = -(e*u.val p j) := by simp [X,show r ≤ j.val by omega]
  rw [h',mul_neg,← mul_assoc,he.idem,add_neg_cancel,one_apply_ne (show p ≠ j by omega),mul_zero,sub_zero]
  exact (Tube O b).zero_mem

theorem column_acts (hψ : Rational δ ψ d O) (L : Lattice O δ)
    (hu : Part e r u) (hr : r < n) (h : 1 ≤ r) (x : Fin r → A) (hx : ∀ i, e*x i = x i)
    (M : UMean A n 0) (f : Gr A n → ℂ) :
    coeff M ψ (right (col hr x) f) u =
      ψ (∑ j, u.val (prev hr h) (pre hr j)*x j) * coeff M ψ f u := by
  have ha : u*col hr x*u⁻¹ ∈ UC A n 0 := ⟨hu.upper hr x hx,fun j hj => (Nat.not_lt_zero _ hj).elim⟩
  rw [coeff_right M ψ,← hu.phase hr h x hx ψ,← coeff_left M hψ L f u ha,inv_mul_cancel_right]

def rowChar (hr : r < n) (h : 1 ≤ r) (ψ : AddChar A ℂ) (u : Gr A n) :
    AddChar (Fin r → A) ℂ where
  toFun x := ψ (∑ j, (u.val (prev hr h) (pre hr j) - (1 : MatA A n) (prev hr h) (pre hr j))*x j)
  map_zero_eq_one' := by simp [ψ.map_zero_eq_one]
  map_add_eq_mul' x y := by simp only [Pi.add_apply,mul_add,sum_add_distrib,ψ.map_add_eq_mul]

theorem rowChar_eval (hψ : Rational δ ψ d O) (L : Lattice O δ)
    (hr : r < n) (h : 1 ≤ r) (u : Gr A n) (x : Fin r → A) :
    star (ψ (∑ j, (1 : MatA A n) (prev hr h) (pre hr j)*x j)) *
      ψ (∑ j, u.val (prev hr h) (pre hr j)*x j) = rowChar hr h ψ u x := by
  let a := ∑ j, (1 : MatA A n) (prev hr h) (pre hr j)*x j
  let z := ∑ j, u.val (prev hr h) (pre hr j)*x j
  change star (ψ a) * ψ z = ψ _
  simp only [sub_mul,sum_sub_distrib]
  change star (ψ a) * ψ z = ψ (z-a)
  conv_lhs => rw [show z = a+(z-a) by abel,ψ.map_add_eq_mul,← mul_assoc,hψ.unitary L,one_mul]

theorem rowChar_test (he : Cut O e) (hψ : Rational δ ψ d O) (L : Lattice O δ)
    (hr : r < n) (h : 1 ≤ r) (hu : Part e r u)
    {c : Aˣ} (hc : c.val ∈ O) (hc' : Tube O c ≤ Tube O d)
    (hf : ∀ z, ∀ a ∈ level O n c, f (z*a) = f z)
    (hn : coeff M ψ f u ≠ 0) (j : Fin r) (y : A) (hy : y ∈ Tube O c) :
    rowChar hr h ψ u (Pi.single j (e*y)) = 1 := by
  classical
  let x : Fin r → A := Pi.single j (e*y)
  have hx (i) : e*x i = x i := by
    by_cases hi : i = j
    · simp [x,hi,← mul_assoc,he.idem]
    simp [x,hi]
  have hl : col hr x ∈ level O n c := by
    apply col_deep hr hc
    intro i
    by_cases hi : i = j
    · simpa [x,hi] using tube_mul he.integral hy
    simp [x,hi]
  have hv := column_acts hψ L hu hr h x hx M f
  rw [show right (col hr x) f = f from funext fun z => hf z _ hl] at hv
  have hh := mul_right_cancel₀ hn (hv.symm.trans (one_mul _).symm)
  have hi := column_acts hψ L (u := (1 : Gr A n)) (e := e) (fun _ _ _ => rfl) hr h x hx M f
  have e₁ : ψ (∑ j, (1 : MatA A n) (prev hr h) (pre hr j)*x j) = 1 := by
    apply hψ.ball
    apply hc'
    apply (Tube O c).sum_mem
    intro i _
    apply tube_mul (clean_one O _ _)
    by_cases hi : i = j
    · simpa [x,hi] using tube_mul he.integral hy
    simp [x,hi]
  change rowChar hr h ψ u x = _
  rw [← rowChar_eval hψ L,e₁,hh,star_one,one_mul]
end
end GlobalGL

namespace GlobalGL
noncomputable section
open Matrix hiding mul_inv_rev inv_inj
open AdelicHN Finset
variable {A F : Type} [CommRing A] [Field F] {O : Subring A} {δ : F →+* A}
  {n r : ℕ} {u v : Gr A n} {d : Aˣ} {ψ : AddChar A ℂ}

variable {e : A} {M : UMean A n 0} {f g : Gr A n → ℂ}

theorem tests (k : Type) [Field k] [Fintype k] [Module k A]
    (L : Lattice O δ) (he : Cut O e) (c t : Aˣ) (r : ℕ) :
    ∃ D : AddSubgroup (Fin r → A), Finite D ∧ (∀ x ∈ D, ∀ i, e*x i = x i) ∧
    ∀ (j : Fin r) (y : A), y ∈ Tube O t → ∃ z, y-z ∈ Tube O c ∧ Pi.single j (e*z) ∈ D := by
  classical
  obtain ⟨T,hT,p,hp⟩ := L.codes t c
  let I := Set.range (fun x : Tube O t => p x.val)
  let _ : Fintype I := Fintype.ofFinite I
  choose z hz using fun i : I => i.property
  let v : Fin r × I → (Fin r → A) := fun a => Pi.single a.1 (e*(z a.2).val)
  let V := Submodule.span k (Set.range v)
  have : Module.Finite k V := Module.Finite.span_of_finite _ (Set.finite_range v)
  have hv : Finite V := Module.finite_of_finite k
  let P : AddSubgroup (Fin r → A) :=
    {/- elements -/carrier := {x | ∀ i, e*x i = x i}
     /- zero     -/zero_mem' := fun i => mul_zero _
     /- addition -/add_mem' := by intro x y hx hy i;rw [Pi.add_apply,mul_add,hx i,hy i]
     /- negation -/neg_mem' := by intro x hx i;rw [Pi.neg_apply,mul_neg,hx i] }
  let D := V.toAddSubgroup ⊓ P
  have fin : Finite D := Finite.of_injective (fun x : D => (⟨x.val,x.property.1⟩ : V))
    (fun _ _ h => Subtype.ext (congrArg (fun q : V => q.val) h))
  refine ⟨D,fin,fun _ hx => hx.2,fun j y hy => ?_⟩
  let i : I := ⟨p y,⟨⟨y,hy⟩,rfl⟩⟩
  refine ⟨(z i).val,hp _ _ hy (z i).property (hz i).symm,⟨Submodule.subset_span ⟨(j,i),rfl⟩,?_⟩⟩
  intro l
  by_cases el : l = j
  · simp [el,← mul_assoc,he.idem]
  simp [el]

theorem test_uniform (hr : r < n) (D : AddSubgroup (Fin r → A)) [Finite D] :
    ∃ S : Finset (Gr A n), S.Nonempty ∧ (∀ a ∈ S, ∃ x ∈ D, a = col hr x) ∧
    ∀ (χ : AddChar (Fin r → A) ℂ) (w : Gr A n → ℂ), (∀ x, w (col hr x) = χ x) →
      (∑ a ∈ S, w a = 0 ∨ ∀ x ∈ D, χ x = 1) := by
  classical
  let _ := Fintype.ofFinite D
  let m : D ↪ Gr A n := ⟨fun x => col hr x.val,fun x y e => Subtype.ext (by
    have eq := congrArg (extra hr) e
    simpa only [extra_col] using eq)⟩
  refine ⟨univ.map m,⟨m 0,mem_map.mpr ⟨0,mem_univ _,rfl⟩⟩,?_,?_⟩
  · intro a ha
    obtain ⟨x,_,rfl⟩ := mem_map.mp ha
    exact ⟨x.val,x.property,rfl⟩
  intro χ w hw
  rw [Finset.sum_map]
  have e : (∑ x : D, w (m x)) = ∑ x : D, χ x.val := sum_congr rfl (fun x _ => hw _)
  rw [e]
  by_cases p : ∀ x ∈ D, χ x = 1
  · exact Or.inr p
  push Not at p
  obtain ⟨y,hy,hny⟩ := p
  left
  have eq : (∑ x : D, χ x.val)*χ y = ∑ x : D, χ x.val := by
    rw [Finset.sum_mul]
    exact Fintype.sum_equiv (Equiv.addRight (⟨y,hy⟩ : D)) _ _ (fun x => (χ.map_add_eq_mul _ _).symm)
  exact (mul_eq_zero.mp (show (∑ x : D, χ x.val)*(χ y-1) = 0 by rw [mul_sub,eq,mul_one,sub_self])).resolve_right
    (sub_ne_zero.mpr hny)

theorem rowTest_exists (k : Type) [Field k] [Fintype k] [Module k A]
    (L : Lattice O δ) (he : Cut O e) (hψ : Rational δ ψ d O) (hn : ψ ≠ 0)
    (M : UMean A n 0) (hf : Fixed O f) (hg : Fixed O g) (hr : r < n-1) :
    Nonempty (RowTest (coeff M ψ) f g {u | Part e r u} {u | Part e (r+1) u}) := by
  classical
  have lt : r+1 < n := by omega
  have pos : 1 ≤ r+1 := by omega
  obtain ⟨a,ha⟩ := hf
  obtain ⟨a',ha'⟩ := hg
  obtain ⟨j,hj,hj'⟩ := L.meet a a'
  obtain ⟨l,hl,hl'⟩ := L.meet j d
  obtain ⟨c,hc,hc'⟩ := L.integral l
  have fixed (v) (hv : v = f ∨ v = g) (z) (u) (hu : u ∈ level O n c) : v (z*u) = v z := by
    have hm := level_mono hl (level_mono hc' hu)
    rcases hv with rfl|rfl
    · exact ha _ u (level_mono hj hm)
    exact ha' _ u (level_mono hj' hm)
  obtain ⟨b,hb⟩ := he.fix L n c
  obtain ⟨B,hB⟩ := annihilator_bound L hψ hn
  let t := B*b⁻¹
  obtain ⟨D,fin,hD,cov⟩ := tests k L he c t (r+1)
  obtain ⟨S,hs,hrep,test⟩ := test_uniform lt D
  let p := prev lt pos
  let q := fun (u v : Gr A n) => ψ (∑ j, u.val p (pre lt j) * extra lt v j)
  refine ⟨⟨S,hs,q,?_,fun _ _ => hψ.unitary L _,?_⟩⟩
  · intro u hu y hy v _
    obtain ⟨x,hx,rfl⟩ := hrep u hu
    have hy' : Part e (r+1) y := by
      rcases hy with rfl|h
      · exact fun _ _ _ => rfl
      exact h
    unfold q
    rw [extra_col]
    exact column_acts hψ L hy' lt pos _ (hD _ hx) M v
  intro u hu
  have hu' : Part e (r+1) u := hu
  rcases test (rowChar lt pos ψ u) (fun v => star (q 1 v)*q u v)
    (fun x => by unfold q;rw [extra_col];exact rowChar_eval hψ L lt pos _ _) with hz|ht
  · exact Or.inl hz
  right
  by_cases nz : ∃ v, (v = f ∨ v = g) ∧ coeff M ψ v u ≠ 0
  · obtain ⟨v,hv,hv'⟩ := nz
    have clos (i : Fin (r+1)) :
        e*(u.val p (pre lt i) - (1 : MatA A n) p (pre lt i)) ∈ Tube O b := by
      let w := u.val p (pre lt i) - (1 : MatA A n) p (pre lt i)
      have ann : Annihilates O ψ (t.val*(e*w)) := by
        intro y hy
        obtain ⟨z,heq,hz⟩ := cov i _ (tin t hy)
        have a' := rowChar_test he hψ L lt pos hu' hc (hc'.trans hl') (fixed v hv) hv' i _ heq
        have hhh := ht _ hz
        let χ := rowChar lt pos ψ u
        have e1 : χ (Pi.single i (e*(t.val*y))) = 1 := by
          rw [show (Pi.single i (e*(t.val*y)) : Fin (r+1) → A) = Pi.single i (e*(t.val*y-z)) + Pi.single i (e*z) by
                rw [← Pi.single_add,← mul_add,sub_add_cancel],χ.map_add_eq_mul]
          exact (congrArg₂ (·*·) a' hhh).trans (one_mul _)
        change ψ (∑ j, (u.val p (pre lt j) - (1 : MatA A n) p (pre lt j))*(Pi.single i (e*(t.val*y)) : Fin (r+1) → A) j) = 1 at e1
        rw [sum_eq_single_of_mem i (mem_univ _),Pi.single_eq_same] at e1
        · rwa [show t.val*(e*w)*y = w*(e*(t.val*y)) by ring]
        intro j _ hji;rw [Pi.single_eq_of_ne hji,mul_zero]
      have hh : B.inv*(B.val*b.inv*(e*w)) ∈ O := hB _ ann
      rw [mul_assoc B.val,← mul_assoc B.inv B.val,B.inv_val,one_mul] at hh
      exact hh
    obtain ⟨a,ha,hau,hclose⟩ := Part.kill he hu' lt pos b clos
    let z := fun j => e*((a*u).val p j - (1 : MatA A n) p j)
    obtain ⟨m,hm,hm'⟩ := hb p z hclose (fun j => by unfold z;rw [← mul_assoc,he.idem])
    have ha' := (UC A n 0).inv_mem ha
    refine ⟨a*u*m⁻¹,row_match p he.idem hm' (fun _ => rfl) hau,phase ψ a⁻¹,fun v hv => ?_⟩
    rw [← coeff_left M hψ L v _ ha',show a⁻¹*(a*u*m⁻¹) = u*m⁻¹ by group,← coeff_right M ψ]
    rw [show right m⁻¹ v = v from funext fun z => fixed v hv z _ ((level O n c).inv_mem hm)]
  refine ⟨1,show Part e r (1 : Gr A n) from fun _ _ _ => rfl,0,fun v hv => ?_⟩
  rw [zero_mul]
  exact Classical.byContradiction fun e => nz ⟨v,hv,e⟩

end
end GlobalGL
