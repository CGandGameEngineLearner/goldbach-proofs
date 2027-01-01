import Mathlib

noncomputable section
namespace Liu85CT
variable {G M V : Type} [Group G] [Group M] [AddCommGroup V] [Module ℂ V]

def good (H : Subgroup G) (f : G → ℂ) : Prop :=
  (∀ a, ∀ b ∈ H, f (b*a) = f a ∧ f (a*b) = f a) ∧
  (Function.support (fun i : G ⧸ H => f (Quotient.out i))).Finite

def act (H : Subgroup G) (σ : Representation ℂ G V) (f : G → ℂ) (v : V) : V :=
  ∑ᶠ i : G ⧸ H, f (Quotient.out i) • σ (Quotient.out i) v

def ct {P : Subgroup G} (K : Subgroup G) (q : P →* M) (s : M →* P)
    (d : M →* ℂˣ) (f : G → ℂ) (m : M) : ℂ :=
  (d m : ℂ) * ∑ᶠ i : ↥(q.ker) ⧸ ((K.comap P.subtype).comap q.ker.subtype),
    f (s m * (Quotient.out i).val).val

end Liu85CT
end

noncomputable section
namespace Liu85CT
variable {G V X : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X]

def fixed (K : Subgroup G) (π : Representation ℂ G X) (x : X) : Prop :=
  ∀ k ∈ K, π k x = x

def regular (B : Submodule ℂ (G → V))
    (stable : ∀ a : G, ∀ u : B, (fun g => u.val (g*a)) ∈ B) : Representation ℂ G B where
  toFun a :=
    { toFun := fun u => ⟨fun g => u.val (g*a),stable a u⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    funext g
    change u.val (g*1) = u.val g
    rw [mul_one]
  map_mul' a b := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    funext g
    change u.val (g*(a*b)) = u.val (g*a*b)
    rw [mul_assoc]

theorem lift_fixed (K : Subgroup G) (ρ : Representation ℂ G V) (π : Representation ℂ G X)
    (p : V →ₗ[ℂ] X) (sur : Function.Surjective p)
    (eqv : ∀ a v, p (ρ a v) = π a (p v))
    (fin : ∀ v, (Set.range fun k : K => ρ k.val v).Finite)
    (x : X) (hx : fixed K π x) : ∃ w, fixed K ρ w ∧ p w = x := by
  classical
  obtain ⟨v,e⟩ := sur x
  let O := Set.range fun k : K => ρ k.val v
  let : Fintype O := (fin v).fintype
  have : Nonempty O := ⟨⟨_,1,rfl⟩⟩
  have n : (Fintype.card O : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have stab (k : K) (i : O) : ρ k.val i.val ∈ O := by
    obtain ⟨i,a,rfl⟩ := i
    exact ⟨k*a,by change ρ (k.val*a.val) v = _; rw [map_mul]; rfl⟩
  let perm (k : K) : Equiv.Perm O :=
    { toFun := fun i => ⟨_,stab k i⟩
      invFun := fun i => ⟨_,stab k⁻¹ i⟩
      left_inv := fun i => Subtype.ext (by
        change ρ (k⁻¹).val (ρ k.val i.val) = i.val
        rw [← mul_apply_eq_comp,← map_mul,Subgroup.coe_inv,inv_mul_cancel,map_one]; rfl)
      right_inv := fun i => Subtype.ext (by
        change ρ k.val (ρ (k⁻¹).val i.val) = i.val
        rw [← mul_apply_eq_comp,← map_mul,Subgroup.coe_inv,mul_inv_cancel,map_one]; rfl) }
  refine ⟨(Fintype.card O : ℂ)⁻¹ • ∑ i : O, i.val,?_,?_⟩
  · intro k hk
    rw [map_smul,map_sum]
    exact congrArg ((Fintype.card O : ℂ)⁻¹ • ·) (Equiv.sum_comp (perm ⟨k,hk⟩) (fun i => i.val))
  · have ep (i : O) : p i.val = x := by
      obtain ⟨i,a,rfl⟩ := i
      change p (ρ a.val v) = x
      rw [eqv,e,hx _ a.property]
    rw [map_smul,map_sum]
    simp only [ep, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ n]

theorem act_sum (K : Subgroup G) (ρ : Representation ℂ G V) (f : G → ℂ)
    (hf : good K f) (v : V) :
    act K ρ f v = ∑ i ∈ hf.2.toFinset, f (Quotient.out i) • ρ (Quotient.out i) v := by
  classical
  apply finsum_eq_sum_of_support_subset
  intro i hi
  exact (Set.Finite.mem_toFinset _).mpr (fun h => hi (by
    change f (Quotient.out i) = 0 at h
    simp [h]))

end Liu85CT
end

noncomputable section
namespace Liu85CT
open scoped Classical
variable {G M V : Type} [Group G] [Group M] [AddCommGroup V] [Module ℂ V]

private abbrev cls (H : Subgroup G) (x : G) : G ⧸ H := QuotientGroup.mk x
private lemma cls_eq (H : Subgroup G) {x y : G} : cls H x = cls H y ↔ x⁻¹ * y ∈ H :=
  QuotientGroup.eq
private lemma cls_out {H : Subgroup G} (i : G ⧸ H) : cls H (Quotient.out i) = i :=
  Quotient.out_eq i

private lemma out_right {A : Type} (H : Subgroup G) (v : G → A)
    (hr : ∀ k ∈ H, ∀ g, v (g*k) = v g) (g : G) :
    v (Quotient.out (cls H g)) = v g := by
  have e := hr _ ((cls_eq H).mp (cls_out (cls H g)).symm) g
  rwa [mul_inv_cancel_left] at e

private lemma same_sum {X Y : Type} (a b : X → Y) (ha : Function.Injective a)
    (hb : Function.Injective b) (ab : ∀ x, ∃ y, b y = a x) (ba : ∀ y, ∃ x, a x = b y)
    (f : Y → ℂ) : (∑ᶠ x, f (a x)) = ∑ᶠ y, f (b y) := by
  choose t ht using ab
  have bij : Function.Bijective t := by
    constructor
    · intro x y e
      exact ha ((ht x).symm.trans ((congrArg b e).trans (ht y)))
    · intro y
      obtain ⟨x,hx⟩ := ba y
      exact ⟨x,hb ((ht x).trans hx)⟩
  refine Eq.trans ?_ (finsum_comp_equiv (Equiv.ofBijective t bij) (f := fun y => f (b y)))
  exact finsum_congr fun x => congrArg f (ht x).symm

private lemma group_sum {X Y : Type} (f : X × Y → ℂ) (hf : (Function.support f).Finite)
    (v : X → V) : (∑ᶠ a, f a • v a.1) = ∑ᶠ i, (∑ᶠ j, f (i,j)) • v i := by
  obtain ⟨S,hS⟩ := hf.exists_finset
  let I := S.image Prod.fst
  let J := S.image Prod.snd
  have mem (i j) (h : f (i,j) ≠ 0) : i ∈ I ∧ j ∈ J := by
    have m := (hS (i,j)).mpr h
    exact ⟨Finset.mem_image_of_mem Prod.fst m,Finset.mem_image_of_mem Prod.snd m⟩
  rw [finsum_eq_sum_of_support_subset _ (s := I ×ˢ J) (by
    rintro ⟨i,j⟩ h
    apply Finset.mem_product.mpr
    apply mem
    intro e
    exact h (by change f (i,j) • v i = 0; rw [e,zero_smul])),Finset.sum_product]
  rw [finsum_eq_sum_of_support_subset _ (s := I) (by
    intro i h
    by_contra hi
    have hz : ∀ j, f (i,j) = 0 := fun j => by
      by_contra ne
      exact hi (mem i j ne).1
    exact h (by change (∑ᶠ j, f (i,j)) • v i = 0
                rw [finsum_eq_zero_of_forall_eq_zero hz,zero_smul]))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finsum_eq_sum_of_support_subset _ (s := J) (fun j hj => (mem i j hj).2),
    Finset.sum_smul]

variable {P : Subgroup G} (K : Subgroup G) (D : Subgroup M)
    (q : P →* M) (s : M →* P) (d : M →* ℂˣ)

private abbrev UC := ↥(q.ker) ⧸ ((K.comap P.subtype).comap q.ker.subtype)
private def entry (m : M) (j : UC K q) := s m * (Quotient.out j).val
private def fiber (m : M) (j : UC K q) := cls K (entry K q s m j).val
private def grid (a : (M ⧸ D) × UC K q) := fiber K q s (Quotient.out a.1) a.2

variable (hdec : ∀ g : G, ∃ b : P, ∃ k : K, g = b.val * k.val)
    (hs : ∀ m, q (s m) = m)
    (hq : ∀ b ∈ K.comap P.subtype, q b ∈ D)
    (hd : ∀ m ∈ D, s m ∈ K.comap P.subtype ∧ d m = 1)

include hs in
private lemma entry_q (m : M) (j : UC K q) : q (entry K q s m j) = m := by
  have h : q (Quotient.out j).val = 1 := (Quotient.out j).property
  rw [entry,map_mul,hs,h,mul_one]

private lemma fiber_inj (m : M) : Function.Injective (fiber K q s m) := by
  intro i j h
  have e := (cls_eq K).mp h
  change (s m * (Quotient.out i).val)⁻¹ * (s m * (Quotient.out j).val) ∈ K.comap P.subtype at e
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left] at e
  have eq : cls ((K.comap P.subtype).comap q.ker.subtype) (Quotient.out i) =
      cls ((K.comap P.subtype).comap q.ker.subtype) (Quotient.out j) := (cls_eq _).mpr e
  rwa [cls_out,cls_out] at eq

include hs hd in
private lemma fiber_cover (m : M) (b : P) (hm : cls D m = cls D (q b)) :
    ∃ i, fiber K q s m i = cls K b.val := by
  let l := m⁻¹ * q b
  have hl := (hd l ((cls_eq D).mp hm)).1
  let u : q.ker := ⟨(s m)⁻¹ * b * (s l)⁻¹,by
    change q ((s m)⁻¹ * b * (s l)⁻¹) = 1
    rw [map_mul,map_mul,map_inv,map_inv,hs,hs]
    exact mul_inv_cancel l⟩
  let H := (K.comap P.subtype).comap q.ker.subtype
  let i : UC K q := cls H u
  have ui : (Quotient.out i).val⁻¹ * u.val ∈ K.comap P.subtype :=
    (cls_eq H).mp (cls_out i)
  refine ⟨i,Eq.trans ?_ (show cls K (s m * u.val).val = cls K b.val from ?_)⟩
  · apply (cls_eq K).mpr
    change (s m * (Quotient.out i).val)⁻¹ * (s m * u.val) ∈ K.comap P.subtype
    rwa [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  · apply (cls_eq K).mpr
    change (s m * ((s m)⁻¹ * b * (s l)⁻¹))⁻¹ * b ∈ K.comap P.subtype
    rwa [← mul_assoc (s m),mul_inv_cancel_left,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]

include hdec hs hq hd in
private lemma grid_bij : Function.Bijective (grid K D q s) := by
  constructor
  · rintro ⟨x,i⟩ ⟨y,j⟩ h
    have m : (entry K q s (Quotient.out x) i)⁻¹ * entry K q s (Quotient.out y) j ∈
        K.comap P.subtype := (cls_eq K).mp h
    have e := hq _ m
    rw [map_mul,map_inv,entry_q K q s hs,entry_q K q s hs] at e
    have xy := (cls_eq D).mpr e
    rw [cls_out,cls_out] at xy
    subst y
    exact Prod.ext rfl (fiber_inj K q s (Quotient.out x) h)
  · intro a
    obtain ⟨b,k,e⟩ := hdec (Quotient.out a)
    let x := cls D (q b)
    obtain ⟨i,hi⟩ := fiber_cover K D q s d hs hd (Quotient.out x) b (cls_out x)
    refine ⟨(x,i),hi.trans (Eq.trans ?_ (cls_out a))⟩
    rw [e,cls_eq,inv_mul_cancel_left]
    exact k.property

include hdec hs hq hd in
private lemma finite_grid (f : G → ℂ) (hf : good K f) :
    (Function.support (fun a : (M ⧸ D) × UC K q =>
      f (entry K q s (Quotient.out a.1) a.2).val)).Finite := by
  have inj := (grid_bij K D q s d hdec hs hq hd).1
  refine (hf.2.preimage inj.injOn).subset ?_
  intro a ha
  change f (Quotient.out (cls K (entry K q s (Quotient.out a.1) a.2).val)) ≠ 0
  rw [out_right K f (fun k hk g => (hf.1 g k hk).2)]
  exact ha

include hdec hs hq hd in
theorem ct_good (f : G → ℂ) (hf : good K f) : good D (ct K q s d f) := by
  constructor
  · intro x a ha
    obtain ⟨hk,hd'⟩ := hd a ha
    constructor
    · unfold ct
      rw [map_mul,hd',one_mul]
      congr 1
      apply finsum_congr
      intro i
      rw [map_mul,mul_assoc]
      exact (hf.1 _ (s a).val hk).1
    · have same (m n : M) (e : cls D m = cls D n) (i : UC K q) :
          ∃ j, fiber K q s n j = fiber K q s m i :=
        fiber_cover K D q s d hs hd n (entry K q s m i) (by rw [entry_q K q s hs,e])
      have xe : cls D x = cls D (x*a) := (cls_eq D).mpr (by rwa [inv_mul_cancel_left])
      have h := same_sum _ _ (fiber_inj K q s (x*a)) (fiber_inj K q s x)
        (same _ _ xe.symm) (same _ _ xe) (fun i => f (Quotient.out i))
      simp only [fiber,out_right K f (fun k hk g => (hf.1 g k hk).2)] at h
      unfold ct
      rw [map_mul,hd',mul_one]
      exact congrArg (fun c => (d x : ℂ) * c) h
  · refine ((finite_grid K D q s d hdec hs hq hd f hf).image Prod.fst).subset ?_
    intro x hx
    change ct K q s d f (Quotient.out x) ≠ 0 at hx
    by_contra h
    have zero (i : UC K q) : f (entry K q s (Quotient.out x) i).val = 0 := by
      by_contra hi
      exact h ⟨(x,i),hi,rfl⟩
    exact hx (mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero zero))

include hdec hs hq hd in
theorem ct_sum (σ : Representation ℂ M V)
    (f : G → ℂ) (hf : good K f) (u : G → V)
    (hu : ∀ (b : P) g, u (b.val*g) = (d (q b) : ℂ) • σ (q b) (u g))
    (hr : ∀ k ∈ K, ∀ g, u (g*k) = u g) :
    (∑ᶠ i : G ⧸ K, f (Quotient.out i) • u (Quotient.out i)) = act D σ (ct K q s d f) (u 1) := by
  let e := Equiv.ofBijective _ (grid_bij K D q s d hdec hs hq hd)
  let w := fun a : (M ⧸ D) × UC K q => f (entry K q s (Quotient.out a.1) a.2).val
  let v := fun x : M ⧸ D => (d (Quotient.out x) : ℂ) • σ (Quotient.out x) (u 1)
  have val (a : (M ⧸ D) × UC K q) :
      u (entry K q s (Quotient.out a.1) a.2).val = v a.1 := by
    have h := hu (entry K q s (Quotient.out a.1) a.2) 1
    rw [mul_one,entry_q K q s hs] at h
    exact h
  calc
    _ = ∑ᶠ a, w a • v a.1 := by
      refine (finsum_comp_equiv e (f := fun i => f (Quotient.out i) • u (Quotient.out i))).symm.trans ?_
      apply finsum_congr
      intro a
      change f (Quotient.out (cls K (entry K q s (Quotient.out a.1) a.2).val)) •
        u (Quotient.out (cls K (entry K q s (Quotient.out a.1) a.2).val)) = _
      rw [out_right K f (fun k hk g => (hf.1 g k hk).2),out_right K u hr,val]
    _ = ∑ᶠ x, (∑ᶠ j, w (x,j)) • v x :=
      group_sum w (finite_grid K D q s d hdec hs hq hd f hf) v
    _ = _ := by
      apply finsum_congr
      intro x
      unfold v
      rw [← mul_smul,mul_comm]
      rfl

end Liu85CT
end

noncomputable section
namespace Liu85CT
open scoped Classical
variable {M V : Type} [Group M] [AddCommGroup V] [Module ℂ V]

private lemma act_out (σ : Representation ℂ M V) (D : Subgroup M)
    (v : V) (hv : fixed D σ v) (x : M) :
    σ (Quotient.out (x : M ⧸ D)) v = σ x v := by
  let y := Quotient.out (x : M ⧸ D)
  have he : (x : M ⧸ D) = ↑y := (Quotient.out_eq _).symm
  have e : σ (x⁻¹*y) v = v := hv _ (QuotientGroup.eq.mp he)
  change σ y v = _
  calc
    _ = σ (x*(x⁻¹*y)) v := by rw [mul_inv_cancel_left]
    _ = σ x v := by rw [map_mul]; exact congrArg (σ x) e

lemma act_fixed (σ : Representation ℂ M V) (D : Subgroup M) (h : M → ℂ)
    (hh : good D h) (v : V) (hv : fixed D σ v) : fixed D σ (act D σ h v) := by
  intro a ha
  let f (i : M ⧸ D) := h (Quotient.out i) • σ (Quotient.out i) v
  obtain ⟨S,hS⟩ := hh.2.exists_finset
  have zero (i : M ⧸ D) (hi : i ∉ S) : f i = 0 := by
    have e : h (Quotient.out i) = 0 := by
      by_contra ne
      exact hi ((hS i).mpr ne)
    simp [f,e]
  have move (i : M ⧸ D) : σ a (f i) = f (a • i) := by
    let x := a * Quotient.out i
    have ix : (x : M ⧸ D) = a • i := by
      change a • (↑(Quotient.out i) : M ⧸ D) = _
      exact congrArg (fun q : M ⧸ D => a • q) (Quotient.out_eq i)
    have hx : h (Quotient.out (x : M ⧸ D)) = h x := by
      have he : (x : M ⧸ D) = ↑(Quotient.out (x : M ⧸ D)) := (Quotient.out_eq _).symm
      have e := (hh.1 x _ (QuotientGroup.eq.mp he)).2
      rwa [mul_inv_cancel_left] at e
    unfold f
    rw [← ix,hx,act_out σ D v hv x,map_smul]
    unfold x
    rw [(hh.1 _ a ha).1,map_mul]
    rfl
  change σ a (∑ᶠ i, f i) = ∑ᶠ i, f i
  calc
    _ = ∑ i ∈ S, σ a (f i) := by
      rw [finsum_eq_sum_of_support_subset f (s := S) (by
        intro i hi; by_contra hn; exact hi (zero i hn)),map_sum]
    _ = ∑ᶠ i, σ a (f i) := by
      symm
      apply finsum_eq_sum_of_support_subset
      intro i hi
      by_contra hn
      exact hi (by simp only [zero i hn,map_zero])
    _ = ∑ᶠ i, f (a • i) := finsum_congr move
    _ = _ := finsum_comp_equiv (MulAction.toPerm a : Equiv.Perm (M ⧸ D)) (f := f)

private lemma orbit_weights {I J Y : Type} [DecidableEq Y] [Fintype I] [Fintype J]
    (r : J → I → Y) (c : I → ℂ) (u : Y → V) (a : ℂ) :
    let H := fun y => a * ∑ j, ∑ i, if r j i = y then c i else 0
    (Function.support H).Finite ∧
      (∑ᶠ y, H y • u y) = a • ∑ j, ∑ i, c i • u (r j i) := by
  intro H
  let S := Finset.univ.image (fun ji : J × I => r ji.1 ji.2)
  have mem (j : J) (i : I) : r j i ∈ S :=
    Finset.mem_image.mpr ⟨(j,i),Finset.mem_univ _,rfl⟩
  have hz (y : Y) (hy : y ∉ S) : H y = 0 := by
    have ne (j : J) (i : I) : r j i ≠ y := fun e => hy (e ▸ mem j i)
    simp [H,ne]
  refine ⟨S.finite_toSet.subset (fun y hy => by by_contra h; exact hy (hz y h)),?_⟩
  rw [finsum_eq_sum_of_support_subset _ (s := S) (by
    intro y hy
    by_contra h
    exact hy (by simp only [hz y h,zero_smul]))]
  simp only [H,mul_smul,← Finset.smul_sum,Finset.sum_smul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem (r j i) (mem j i)]
  · simp
  · intro y _ ne
    rw [ite_eq_right (Ne.symm ne),zero_smul]

end Liu85CT
end

noncomputable section
namespace Liu85CT
open scoped Classical
variable {M V : Type} [Group M] [AddCommGroup V] [Module ℂ V]

/-- Average over the orbit of the whole tuple of cosets, so that all
summands are moved by the same element of D. -/
private lemma tuple_average (σ : Representation ℂ M V) (D : Subgroup M)
    (fin : ∀ m : M, (Set.range (fun a : D => (QuotientGroup.mk (a.val*m) : M ⧸ D))).Finite)
    (v : V) (hv : fixed D σ v) (w : V) (hw : fixed D σ w)
    {I : Type} [Fintype I] (b : I → M) (c : I → ℂ)
    (he : ∑ i, c i • σ (b i) v = w) :
    ∃ h, good D h ∧ act D σ h v = w := by
  let q (a : D) (i : I) : M ⧸ D := ↑(a.val*b i)
  let J := Set.range q
  let Y (i : I) := Set.range (fun a : D => q a i)
  have yi : ∀ i, Finite ↥(Y i) := fun i => fin (b i)
  have mem (j : J) (i : I) : j.val i ∈ Y i := by
    obtain ⟨a,ha⟩ := j.property
    exact ⟨a,congrFun ha i⟩
  let emb (j : J) (i : I) : Y i := ⟨j.val i,mem j i⟩
  have fj : Finite ↥J := Finite.of_injective emb (by
    intro j k h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i)))
  let _ := Fintype.ofFinite ↥J
  have : Nonempty ↥J := ⟨⟨q 1,1,rfl⟩⟩
  let move (a : D) (j : J) : J := ⟨fun i => a.val • j.val i,by
    obtain ⟨d,hd⟩ := j.property
    refine ⟨a*d,?_⟩
    rw [← hd]
    funext i
    change (↑(a.val*d.val*b i) : M ⧸ D) = ↑(a.val*(d.val*b i))
    rw [mul_assoc]⟩
  let perm (a : D) : Equiv.Perm ↥J :=
    { toFun := move a
      invFun := move a⁻¹
      left_inv := fun j => Subtype.ext (funext fun i => inv_smul_smul a.val (j.val i))
      right_inv := fun j => Subtype.ext (funext fun i => smul_inv_smul a.val (j.val i)) }
  let C := (Fintype.card ↥J : ℂ)⁻¹
  let H (x : M ⧸ D) := C * ∑ j : J, ∑ i, if j.val i = x then c i else 0
  have left (a : D) (x : M ⧸ D) : H (a.val • x) = H x := by
    unfold H
    apply congrArg (fun z : ℂ => C*z)
    symm
    refine Fintype.sum_equiv (perm a) _ _ fun j => ?_
    apply Finset.sum_congr rfl
    intro i _
    have eq : a.val • j.val i = a.val • x ↔ j.val i = x :=
      (MulAction.toPerm a.val : Equiv.Perm (M ⧸ D)).injective.eq_iff
    change (if j.val i = x then c i else 0) =
      (if a.val • j.val i = a.val • x then c i else 0)
    simp only [eq]
  let u (x : M ⧸ D) := σ (Quotient.out x) v
  obtain ⟨finite,eval⟩ := orbit_weights (fun j : J => j.val) c u C
  have value (j : J) : (∑ i, c i • u (j.val i)) = w := by
    obtain ⟨a,ha⟩ := j.property
    rw [← ha]
    have e := (congrArg (σ a.val) he).trans (hw _ a.property)
    rw [map_sum] at e
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro i _
    change c i • σ (Quotient.out (↑(a.val*b i) : M ⧸ D)) v = _
    rw [act_out σ D v hv (a.val*b i),map_mul,map_smul]
    rfl
  let h (m : M) := H (m : M ⧸ D)
  have rep (i : M ⧸ D) : h (Quotient.out i) = H i := congrArg H (Quotient.out_eq i)
  refine ⟨h,⟨?_,?_⟩,?_⟩
  · intro m a ha
    refine ⟨left ⟨a,ha⟩ (m : M ⧸ D),congrArg H ?_⟩
    symm
    exact QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact ha)
  · simp only [rep]
    exact finite
  · unfold act
    simp only [rep]
    refine Eq.trans eval ?_
    simp only [value,Finset.sum_const,Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne' :
      (Fintype.card ↥J : ℂ) ≠ 0) w

lemma act_onto (σ : Representation ℂ M V) (D : Subgroup M)
    (fin : ∀ m : M, (Set.range (fun a : D => (QuotientGroup.mk (a.val*m) : M ⧸ D))).Finite)
    (irr : ∀ v : V, v ≠ 0 → Submodule.span ℂ (Set.range fun m => σ m v) = ⊤)
    (v : V) (hv : fixed D σ v) (nv : v ≠ 0) (w : V) (hw : fixed D σ w) :
    ∃ h, good D h ∧ act D σ h v = w := by
  have hm : w ∈ Submodule.span ℂ (Set.range fun m => σ m v) := by
    rw [irr v nv]
    exact Submodule.mem_top
  obtain ⟨l,hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  refine tuple_average σ D fin v hv w hw (fun i : ↥l.support => i.val)
    (fun i => l i.val) ?_
  change ∑ i ∈ l.support.attach, l i.val • σ i.val v = w
  rw [Finset.sum_attach l.support (fun i => l i • σ i v)]
  exact hl

end Liu85CT
end

noncomputable section
namespace Liu85CT

-- A resolvent family cannot exist at every complex scalar in this dimension.
private theorem parameterEigenvector {V : Type} [AddCommGroup V] [Module ℂ V]
    (hsize : ∀ y : ℂ → V, ¬ LinearIndependent ℂ y) (f : Module.End ℂ V)
    (v : V) (hv : v ≠ 0)
    (hdiv : ∀ a : ℂ, f v ≠ a • v → ∃ x, f x = v + a • x) :
    ∃ a : ℂ, ∃ x : V, x ≠ 0 ∧ f x = a • x := by
  classical
  by_contra! h
  choose x hx using fun a => hdiv a (h a v hv)
  let S := Submodule.span ℂ (Set.range x)
  have hS : v ∉ S := by
    intro hmem
    obtain ⟨t, ht, hvt⟩ := Submodule.mem_span_finite_of_mem_span hmem
    let P := Submodule.span ℂ (t : Set V)
    have hinv : ∀ y ∈ P, f y ∈ P := by
      suffices P ≤ P.comap f from fun y hy => this hy
      refine Submodule.span_le.mpr ?_
      intro y hy
      obtain ⟨a, rfl⟩ := ht hy
      change f (x a) ∈ P
      rw [hx]
      exact P.add_mem hvt (P.smul_mem a (Submodule.subset_span hy))
    let _ : Nontrivial P := ⟨⟨⟨v, hvt⟩, 0, fun e => hv (congrArg Subtype.val e)⟩⟩
    let _ : FiniteDimensional ℂ P := Module.Finite.span_finset ℂ t
    obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (f.restrict hinv)
    obtain ⟨y, hy⟩ := ha.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hy
    exact h a y (fun e => hy.2 (Subtype.ext e)) (congrArg Subtype.val hy.1)
  -- A linear functional that kills all the divisions and takes v to 1.
  let g := LinearMap.toSpanSingleton ℂ (V ⧸ S) (S.mkQ v)
  have hg : LinearMap.ker g = ⊥ := by
    apply eq_bot_iff.mpr
    intro a ha
    change a • S.mkQ v = 0 at ha
    exact (smul_eq_zero.mp ha).resolve_right (fun e =>
      hS ((Submodule.Quotient.mk_eq_zero S).mp e))
  obtain ⟨l, hl⟩ := g.exists_leftInverse_of_injective hg
  have hlv : l (S.mkQ v) = 1 := by
    have e := DFunLike.congr_fun hl (1 : ℂ)
    simpa [g] using e
  let T : Module.End ℂ V := f - ((l.comp S.mkQ).comp f).smulRight v
  have hT : ∀ a : ℂ, T.HasEigenvector (id a) (x a) := by
    intro a
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    constructor
    · have he : S.mkQ (x a) = 0 :=
        (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨a, rfl⟩)
      change f (x a) - l (S.mkQ (f (x a))) • v = a • x a
      have hproj : S.mkQ (f (x a)) = S.mkQ v := by
        rw [hx, map_add, map_smul, he, smul_zero, add_zero]
      rw [hproj, hlv, one_smul, hx, add_sub_cancel_left]
    · intro he
      have eq := hx a
      simp [he, hv.symm] at eq
  exact hsize x (T.eigenvectors_linearIndependent' id Function.injective_id x hT)

variable {M V : Type} [Group M] [AddCommGroup V] [Module ℂ V]

private def testEnd (D : Subgroup M) (σ : Representation ℂ M V) (h : M → ℂ)
    (hh : good D h) : Module.End ℂ V where
  toFun := act D σ h
  map_add' := by
    intro x y
    simp only [act_sum D σ h hh, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    simp only [act_sum D σ h hh, map_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem scalar (D : Subgroup M) [Countable (M ⧸ D)] (σ : Representation ℂ M V)
    (irr : ∀ v : V, v ≠ 0 → Submodule.span ℂ (Set.range fun m => σ m v) = ⊤)
    (comm : ∀ h l, good D h → good D l → ∀ v, fixed D σ v →
      act D σ h (act D σ l v) = act D σ l (act D σ h v))
    (pres : ∀ h, good D h → ∀ v, fixed D σ v → fixed D σ (act D σ h v))
    (cyc : ∀ v, v ≠ 0 → fixed D σ v → ∀ w, fixed D σ w →
      ∃ h, good D h ∧ act D σ h v = w)
    (v : V) (nv : v ≠ 0) (fv : fixed D σ v) :
    ∃ χ : (M → ℂ) → ℂ, (∀ w, fixed D σ w → ∃ c : ℂ, w = c • v) ∧
      ∀ h, good D h → ∀ w, fixed D σ w → act D σ h w = χ h • w := by
  classical
  let U : Submodule ℂ V :=
    ⟨⟨⟨{w | fixed D σ w}, fun {x y} hx hy k hk => by rw [map_add, hx k hk, hy k hk]⟩,
      fun k _ => map_zero (σ k)⟩, fun c x hx k hk => by rw [map_smul, hx k hk]⟩
  let u : M ⧸ D → V := fun i => σ (Quotient.out i) v
  have hu : U ≤ Submodule.span ℂ (Set.range u) := by
    apply le_trans (le_top : U ≤ ⊤)
    rw [← irr v nv]
    apply Submodule.span_le.mpr
    rintro _ ⟨m,rfl⟩
    let i : M ⧸ D := QuotientGroup.mk m
    have hm : (Quotient.out i)⁻¹ * m ∈ D := QuotientGroup.eq.mp (Quotient.out_eq i)
    have e := congrArg (σ (Quotient.out i)) (fv _ hm)
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left] at e
    exact Submodule.subset_span ⟨i, e.symm⟩
  have size : ∀ y : ℂ → U, ¬ LinearIndependent ℂ y := by
    intro y hy
    have hs := (hy.map' (Submodule.inclusion hu)
      (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective hu))).cardinal_le_rank
    let : Countable (Set.range u) := Set.countable_range u
    rw [Cardinal.mk_complex] at hs
    exact Cardinal.aleph0_lt_continuum.not_ge
      ((hs.trans (rank_span_le (Set.range u))).trans Cardinal.mk_le_aleph0)
  have scalar' (h : M → ℂ) : ∃ c : ℂ, good D h →
      ∀ w, fixed D σ w → act D σ h w = c • w := by
    by_cases hh : good D h
    · have stable : ∀ x ∈ U, testEnd D σ h hh x ∈ U := pres h hh
      let T := (testEnd D σ h hh).restrict stable
      let v₀ : U := ⟨v,fv⟩
      have div (a : ℂ) (ha : T v₀ ≠ a • v₀) : ∃ x, T x = v₀ + a • x := by
        let z := T v₀ - a • v₀
        have nz : z.val ≠ 0 := fun hz => sub_ne_zero.mpr ha (Subtype.ext hz)
        obtain ⟨l,hl,e⟩ := cyc z.val nz z.property v fv
        refine ⟨⟨act D σ l v, pres l hl v fv⟩,Subtype.ext ?_⟩
        change act D σ h (act D σ l v) = v + a • act D σ l v
        change testEnd D σ l hl (act D σ h v - a • v) = v at e
        rw [map_sub, map_smul] at e
        rw [comm h l hh hl v fv]
        exact sub_eq_iff_eq_add.mp e
      obtain ⟨a,x,nx,ex⟩ := parameterEigenvector size T v₀
        (fun e => nv (congrArg Subtype.val e)) div
      refine ⟨a, fun _ w fw => ?_⟩
      obtain ⟨l,hl,rfl⟩ := cyc x.val (fun e => nx (Subtype.ext e)) x.property w fw
      have ex' : act D σ h x.val = a • x.val := congrArg Subtype.val ex
      rw [comm h l hh hl x.val x.property,ex']
      exact map_smul (testEnd D σ l hl) a x.val
    · exact ⟨0, fun hgood => (hh hgood).elim⟩
  choose χ hχ using scalar'
  refine ⟨χ,?_,hχ⟩
  intro w fw
  obtain ⟨h,hh,rfl⟩ := cyc v nv fv w fw
  exact ⟨χ h,hχ h hh v fv⟩

end Liu85CT
end

open Liu85CT in
theorem Conjectures.LanglandsBridges.V4FunSphericalQuotientConstantTerm : (by
  classical
  exact
    ∀ (G M V X : Type) [Group G] [Group M] [AddCommGroup V] [Module ℂ V]
      [AddCommGroup X] [Module ℂ X] (P K : Subgroup G) (D : Subgroup M)
      [Countable (M ⧸ D)] (q : P →* M) (s : M →* P) (d : M →* ℂˣ)
      (σ : Representation ℂ M V) (π : Representation ℂ G X)
      (B : Submodule ℂ (G → V)) (p : B →ₗ[ℂ] X) (x : X),
    let J := K.comap P.subtype
    let tr := fun (g : G) (u : G → V) (a : G) => u (a*g)
    let right := fun u : G → V => ∀ k ∈ K, tr k u = u
    let fixM := fun v : V => ∀ a ∈ D, σ a v = v
    let fixG := fun y : X => ∀ a ∈ K, π a y = y
    let good := fun {A : Type} [Group A] (H : Subgroup A) (f : A → ℂ) =>
      (∀ a, ∀ b ∈ H, f (b*a) = f a ∧ f (a*b) = f a) ∧
      (Function.support (fun i : A ⧸ H => f (Quotient.out i))).Finite
    let actM := fun (h : M → ℂ) (v : V) =>
      ∑ᶠ i : M ⧸ D, h (Quotient.out i) • σ (Quotient.out i) v
    let actG := fun (f : G → ℂ) (y : X) =>
      ∑ᶠ i : G ⧸ K, f (Quotient.out i) • π (Quotient.out i) y
    let ct := fun (f : G → ℂ) (m : M) =>
      (d m : ℂ) * ∑ᶠ i : ↥(q.ker) ⧸ (J.comap q.ker.subtype),
        f (s m * (Quotient.out i).val).val
    (∀ g : G, ∃ b : P, ∃ k : K, g = b.val * k.val) →
    (∀ m, q (s m) = m) → (∀ b ∈ J, q b ∈ D) →
    (∀ m ∈ D, s m ∈ J ∧ d m = 1) →
    (∀ m : M, (Set.range (fun a : D => (QuotientGroup.mk (a.val*m) : M ⧸ D))).Finite) →
    (∀ v : V, v ≠ 0 → Submodule.span ℂ (Set.range fun m => σ m v) = ⊤) →
    (∀ h l, good D h → good D l → ∀ v, fixM v → actM h (actM l v) = actM l (actM h v)) →
    (∀ (u : B) (b : P) g, u.val (b.val*g) = (d (q b) : ℂ) • σ (q b) (u.val g)) →
    (∀ u : B, (Set.range fun k : K => tr k.val u.val).Finite) →
    (∀ (a : G) (u : B), ∃ w : B, w.val = tr a u.val ∧ p w = π a (p u)) →
    Function.Surjective p → x ≠ 0 → fixG x →
    ∃ (u : B) (χ : (M → ℂ) → ℂ),
      right u.val ∧ p u = x ∧ u.val 1 ≠ 0 ∧ fixM (u.val 1) ∧
      (∀ v, fixM v → ∃ c : ℂ, v = c • u.val 1) ∧
      (∀ y, fixG y → ∃! w : B, right w.val ∧ p w = y) ∧
      (∀ y, fixG y → ∃ c : ℂ, y = c • x) ∧
      (∀ h, good D h → ∀ v, fixM v → actM h v = χ h • v) ∧
      ∀ f, good K f → good D (ct f) ∧
        (∀ g : G, (∑ᶠ i : G ⧸ K, f (Quotient.out i) • u.val (g * Quotient.out i)) =
          χ (ct f) • u.val g) ∧
        ∀ y, fixG y → actG f y = χ (ct f) • y) := by
  classical
  intro G M V X _ _ _ _ _ _ P K D _ q s d σ π B p x J tr right fixM fixG
    good₀ actM actG ct₀ dec qs qj sd fin irr comm cov orbit moves sur nx fx
  have stable (a : G) (u : B) : (fun g => u.val (g*a)) ∈ B := by
    obtain ⟨w,e,_⟩ := moves a u
    change tr a u.val ∈ B
    rw [← e]
    exact w.property
  let ρ := regular B stable
  have eqv (a : G) (v : B) : p (ρ a v) = π a (p v) := by
    obtain ⟨w,e,h⟩ := moves a v
    exact (congrArg p (show ρ a v = w from Subtype.ext e.symm)).trans h
  have fρ (v : B) : (Set.range fun k : K => ρ k.val v).Finite := by
    apply Set.Finite.of_finite_image (f := fun w : B => w.val) _ Subtype.val_injective.injOn
    rw [← Set.range_comp]
    exact orbit v
  have lift (y : X) (fy : fixG y) := lift_fixed K ρ π p sur eqv fρ y fy
  have rightρ (w : B) : fixed K ρ w ↔ right w.val := by
    exact ⟨fun h k hk => congrArg Subtype.val (h k hk),fun h k hk => Subtype.ext (h k hk)⟩
  have re (v : B) (hv : fixed K ρ v) (k : G) (hk : k ∈ K) (g : G) :
      v.val (g*k) = v.val g := congrFun ((rightρ v).mp hv k hk) g
  have recover (v : B) (hv : fixed K ρ v) (b : P) (k : K) :
      v.val (b.val*k.val) = (d (q b) : ℂ) • σ (q b) (v.val 1) := by
    have e := re v hv k.val k.property 1
    rw [one_mul] at e
    rw [cov,e]
  have unique (v w : B) (hv : fixed K ρ v) (hw : fixed K ρ w)
      (ev : v.val 1 = w.val 1) : v = w := by
    apply Subtype.ext
    funext g
    obtain ⟨b,k,rfl⟩ := dec g
    rw [recover v hv,recover w hw,ev]
  have valfix (v : B) (hv : fixed K ρ v) : fixed D σ (v.val 1) := by
    intro m hm
    obtain ⟨h,d1⟩ := sd m hm
    have e := cov v (s m) 1
    rw [qs,d1,Units.val_one,one_smul,mul_one] at e
    exact e.symm.trans (by simpa only [one_mul] using re v hv (s m).val h 1)
  obtain ⟨u,hu,pu⟩ := lift x fx
  have fu := valfix u hu
  have nu : u.val 1 ≠ 0 := by
    intro e
    have eq := unique u 0 hu (fun a _ => map_zero (ρ a)) e
    exact nx (pu.symm.trans (by rw [eq,map_zero]))
  obtain ⟨χ,line,eigen⟩ := scalar D σ irr comm (act_fixed σ D)
    (fun v nv fv w fw => act_onto σ D fin irr v fv nv w fw) _ nu fu
  have span (v : B) (hv : fixed K ρ v) : ∃ c : ℂ, v = c • u := by
    obtain ⟨c,hc⟩ := line _ (valfix v hv)
    exact ⟨c,unique v _ hv (fun k hk => by rw [map_smul,hu k hk]) hc⟩
  have mono (v w : B) (hv : fixed K ρ v) (hw : fixed K ρ w) (e : p v = p w) : v = w := by
    obtain ⟨a,rfl⟩ := span v hv
    obtain ⟨b,rfl⟩ := span w hw
    rw [map_smul,map_smul,pu] at e
    rw [smul_left_injective ℂ nx e]
  refine ⟨u,χ,(rightρ u).mp hu,pu,nu,fu,line,?_,?_,eigen,?_⟩
  · intro y hy
    obtain ⟨v,hv,pv⟩ := lift y hy
    exact ⟨v,⟨(rightρ v).mp hv,pv⟩,fun w hw =>
      mono w v ((rightρ w).mpr hw.1) hv (hw.2.trans pv.symm)⟩
  · intro y hy
    obtain ⟨v,hv,pv⟩ := lift y hy
    obtain ⟨c,rfl⟩ := span v hv
    exact ⟨c,pv.symm.trans (by rw [map_smul,pu])⟩
  intro f hf
  have hc := ct_good K D q s d dec qs qj sd f hf
  let c := χ (ct K q s d f)
  have atg (v : B) (g : G) : (act K ρ f v).val g =
      ∑ᶠ i : G ⧸ K, f (Quotient.out i) • v.val (g * Quotient.out i) := by
    rw [act_sum K ρ f hf,Submodule.coe_sum,Finset.sum_apply]
    symm
    apply finsum_eq_sum_of_support_subset
    intro i hi
    exact (Set.Finite.mem_toFinset _).mpr (fun h => hi (by
      change f (Quotient.out i) = 0 at h
      simp [h]))
  have eigenB (v : B) (hv : fixed K ρ v) : act K ρ f v = c • v := by
    apply unique _ _ (act_fixed ρ K f hf _ hv) (fun k hk => by rw [map_smul,hv k hk])
    rw [atg]
    simp only [one_mul]
    exact (ct_sum K D q s d dec qs qj sd σ f hf v.val (cov v) (re v hv)).trans
      (eigen _ hc _ (valfix v hv))
  refine ⟨hc,fun g => (atg u g).symm.trans (congrArg (fun v : B => v.val g) (eigenB u hu)),?_⟩
  intro y hy
  obtain ⟨v,hv,rfl⟩ := lift y hy
  have eq := congrArg p (eigenB v hv)
  rw [act_sum K ρ f hf,map_sum,map_smul] at eq
  simp only [map_smul,eqv] at eq
  change act K π f (p v) = c • p v
  rw [act_sum K π f hf]
  exact eq
