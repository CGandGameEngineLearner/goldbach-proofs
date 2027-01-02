-- Adapted from the community proof Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.Stage1 in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 4bebf5f3026a2ed8d5bfef14f854847db0e2c5d3.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.Dense
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.ModelTurns
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.DualHeight
import Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.PairedKernel




namespace PinDense
noncomputable section
open FL ResearchSupport.Defs.Ramanujan.PinOnlyC3 PinFlag Orbit4 PinnedJet PinBundle PinRigidity
variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G : Subgroup (Sq K n)ˣ}
    {T : TorusChart r G} {w : Fin n → Xr r} {R : Finset (Xr r × Xr r)}
    {Δ : Finset (Xr r)} {p : Xr r → Sq K n} {b : Xr r → Xr r}
    {u v : Xr r → K → G}

def chamber (T : TorusChart r G) (Δ : Finset (Xr r)) :=
  ∃ H : Weight r →+ ℤ, (∀ x, Positive T G x → H x ≠ 0) ∧
    (∀ a, extreme (pos T H) a → a ∈ Δ)

set_option maxHeartbeats 1700000 in
theorem density (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (hc : chamber T Δ)
    (hp : ∀ x ∈ Δ, FullPair T w x (b x) (p x) (u x) (v x)) :
    ∀ P : MP K n, (∀ m ∈ Subgroup.closure (generators (TSet G w) Δ u v),
      MvPolynomial.eval (point m.val) P = 0) → ∀ m : G, MvPolynomial.eval (point m.val) P = 0 := by
  classical
  let Q := generators (TSet G w) Δ u v
  let S := G.subtype '' Q
  let L := Subgroup.closure S
  have gr := PinLines.geom h
  have hl : L ≤ G := (Subgroup.closure_le _).mpr (by rintro _ ⟨x,_,rfl⟩; exact x.property)
  have htS : ∀ x ∈ T.t.range, x ∈ S := by
    rintro _ ⟨t,rfl⟩
    exact ⟨PinLines.diag T t,Or.inl ⟨t,ht t⟩,rfl⟩
  have htL : T.t.range ≤ L := fun x hx => Subgroup.subset_closure (htS x hx)
  have hu (x) (hx : x ∈ Δ) (s) : (u x s).val ∈ S :=
    ⟨u x s,Or.inr ⟨x,hx,s,Or.inl rfl⟩,rfl⟩
  have hv (x) (hx : x ∈ Δ) (s) : (v x s).val ∈ S :=
    ⟨v x s,Or.inr ⟨x,hx,s,Or.inr rfl⟩,rfl⟩
  have hi : ZIrreducible L := by
    apply generated_irred
    have ray {a : Xr r} {f : K → G} (s : K) (hf : RootMap T G a (fun t => (f t).val))
        (hs : ∀ y, (f y).val ∈ S) :
        ∃ B : Subgroup (MatGroup n K), B ≤ L ∧ (f s).val ∈ B ∧ ZIrreducible B := by
      refine ⟨posStream T G a,?_,root_in_posStream gr.1 hf s,
        posStream_irred (stable_of_le T.inside) hf.1⟩
      intro y hy
      obtain ⟨t,rfl⟩ := (PinLines.full gr hf).ge hy
      exact Subgroup.subset_closure (hs t)
    rintro _ ⟨m,(⟨t,htm⟩|⟨x,hx,s,rfl|rfl⟩),rfl⟩
    · exact ⟨T.t.range,htL,⟨t,Units.ext ((ht t).trans htm.symm)⟩,torus_irred T⟩
    · exact ray s (hp x hx).pos (hu x hx)
    · exact ray s (hp x hx).neg (hv x hx)
  obtain ⟨H,hr,hs⟩ := hc
  have covers := all_positive gr hl H hr (by
    intro x hx
    have hh := hs x hx
    have hU : ∀ a, (u x a).val ∈ L := fun a => Subgroup.subset_closure (hu x hh a)
    have hV : ∀ a, (v x a).val ∈ L := fun a => Subgroup.subset_closure (hv x hh a)
    have hm := (hp x hh).pos
    exact ⟨⟨_,hm.1,hm.2.1,hm.2.2.1,hU,hm.2.2.2.2⟩,_,(hp x hh).in_subgroup L hU hV⟩)
  have all : G ≤ hull L := all_roots_group T gr.2.1 gr.1 (hull_le hl gr.1)
    (hull_irred hi) (hull_closed L) (htL.trans (le_hull L))
    (fun {_} {_} hroot => PinLines.full gr hroot)
    (fun x hx => pos_mono T (le_hull L) (covers x hx))
  intro P hz m
  apply (all m.property) P
  intro y hy
  have hmap : L ≤ (Subgroup.closure Q).map G.subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨z,hz',rfl⟩
    exact ⟨z,Subgroup.subset_closure hz',rfl⟩
  obtain ⟨z,hz',rfl⟩ := hmap hy
  exact hz z hz'

theorem dense_pins (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (hc : chamber T Δ) (hm : ∀ x ∈ Δ, ∃ y, (x,y) ∈ R)
    (hp : ∀ x ∈ Δ, pinning G w x (p x)) : DenseGenerators G w Δ p := by
  classical
  have hchoice (x : Xr r) : ∃ y, x ∈ Δ → (x,y) ∈ R := by
    by_cases hx : x ∈ Δ
    · obtain ⟨y,hy⟩ := hm x hx
      exact ⟨y,fun _ => hy⟩
    · exact ⟨0,fun h => False.elim (hx h)⟩
  choose b hb using hchoice
  obtain ⟨u,v,hf⟩ := PinFlag.family h ht b hb p hp
  exact ⟨u,v,fun x => PinFlag.coroot T (b x),fun x hx => (hf x hx).data,density h ht hc hf⟩

end
end PinDense




namespace PinSpread
open Orbit4 PinnedJet PinBundle PinnedPatch PinOpen MvPolynomial
noncomputable section
variable {n r : ℕ} {K : Type} [Field K] {G : Subgroup (Sq K n)ˣ}
def Dense (J : Subgroup (G × G)) :=
  ∀ p : MP K n, (∀ y : J, eval (point y.val.1.val) p = 0) →
    ∀ x : G, eval (point x.val) p = 0

def denominators (J : Subgroup (G × G)) (f : J → K) : Ideal (Poly K n) := by
  refine { carrier := {d | ∃ p : Poly K n, ∀ x : J, eval (point x.val.1.val) d * f x = eval (point x.val.1.val) p}, add_mem' := ?_,
           zero_mem' := ⟨0, fun x => by rw [map_zero,zero_mul]⟩, smul_mem' := ?_ }
  · rintro a b ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q,fun x => by rw [map_add,add_mul,hp,hq,map_add]⟩
  · rintro a b ⟨p,hp⟩
    refine ⟨a*p,fun x => ?_⟩
    rw [smul_eq_mul,map_mul,mul_assoc,hp,map_mul]

theorem patch [IsAlgClosed K] (hclosed : closedG G (RingHom.id K)) (J : Subgroup (G × G)) (f : J → K)
    (hl : ∀ x : G, ∃ d ∈ denominators J f, eval (point x.val) d ≠ 0) :
    ∃ p : Poly K n, ∀ x : J, eval (point x.val.1.val) p = f x := by
  classical
  have top : denominators J f = ⊤ := by
    by_contra h
    obtain ⟨M,hmax,hM⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨y,rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hmax
    have zero (d : Poly K n) (hd : d ∈ denominators J f) : eval y d = 0 := by
      have e := (mem_vanishingIdeal_singleton_iff y d).mp (hM hd)
      simpa only [aeval_eq_eval] using e
    obtain ⟨x,hx⟩ := read_units G (RingHom.id K) hclosed y (by
      intro d hd
      change eval y d = 0
      apply zero
      refine ⟨0, fun z => ?_⟩
      have he : eval (point z.val.1.val) d = 0 := hd z.val.1.val z.val.1.property
      rw [he,zero_mul,map_zero])
    obtain ⟨d,hd,hn⟩ := hl x
    exact hn (hx.symm ▸ zero d hd)
  have h : (1 : Poly K n) ∈ denominators J f := top.symm ▸ (show (1 : Poly K n) ∈ (⊤ : Ideal (Poly K n)) from trivial)
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun x => by simpa using (hp x).symm⟩


variable {J : Subgroup (G × G)}

def Fraction (J : Subgroup (G × G)) :=
  ∃ (d : MP K n) (P : Idx n → MP K n), eval (base K n) d ≠ 0 ∧
    ∀ (y : J) i, eval (point y.val.1.val) (P i) =
      eval (point y.val.1.val) d * point y.val.2.val i

theorem poly_global [IsAlgClosed K] (hc : closedG G (RingHom.id K))
    (hi : Dense J) (hf : Fraction J) :
    ∃ F : Idx n → MP K n, ∀ (y : J) i, eval (point y.val.1.val) (F i) = point y.val.2.val i := by
  classical
  obtain ⟨d,P,hd,hP⟩ := hf
  have each (i : Idx n) : ∃ f : MP K n, ∀ y : J,
      eval (point y.val.1.val) f = point y.val.2.val i := by
    apply patch hc J (fun y => point y.val.2.val i)
    intro x
    obtain ⟨b,hb⟩ : ∃ b : J, eval (point (b.val.1.val*x.val)) d ≠ 0 := by
      by_contra! hn
      have hzero : ∀ z : G, PinDense.ev (PinDense.right x.val d) z.val = 0 := by
        apply hi
        intro y
        change PinDense.ev (PinDense.right x.val d) y.val.1.val = 0
        rw [PinDense.ev_right]
        exact hn y
      have h := hzero x⁻¹
      rw [PinDense.ev_right,show (x⁻¹).val*x.val = 1 from inv_mul_cancel x.val] at h
      exact hd h
    refine ⟨bind₁ (left b.val.1.val) d,?_,by rwa [shift]⟩
    refine ⟨bind₁ (left b.val.1.val) (mix b.val.2.val⁻¹ P i),?_⟩
    intro y
    rw [shift,shift]
    have hm := mix_eval b.val.2.val⁻¹ (b.val.1.val*y.val.1.val)
      (b.val.2.val*y.val.2.val) (eval (point (b.val.1.val*y.val.1.val)) d) P (hP (b*y)) i
    rw [inv_mul_cancel_left] at hm
    exact hm.symm
  choose F hF using each
  exact ⟨F,fun y i => hF i y⟩

theorem eq_of_point {u v : G} (h : ∀ i, point u.val i = point v.val i) : u = v := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  exact h (true,i,j)

theorem equalizer (hi : Dense J) (p q : MP K n)
    (h : ∀ y : J, eval (point y.val.1.val) p = eval (point y.val.1.val) q)
    (x : G) : eval (point x.val) p = eval (point x.val) q := by
  have he := hi (p-q) (fun y => by rw [map_sub,h y,sub_self]) x
  rwa [map_sub,sub_eq_zero] at he

set_option maxHeartbeats 580000 in
theorem spread [IsAlgClosed K] (hc : closedG G (RingHom.id K))
    (hi : Dense J) (hf : Fraction J) :
    ∃ (e : G →* G) (F : Idx n → MP K n), (∀ (x : G) i,
      eval (point x.val) (F i) = point (e x).val i) ∧ ∀ y : J, e y.val.1 = y.val.2 := by
  obtain ⟨F,hF⟩ := poly_global hc hi hf
  have some (x : G) : ∃ y : G, point y.val = (fun i => eval (point x.val) (F i)) := by
    apply read_units G (RingHom.id K) hc
    intro p hp
    change eval (fun i => eval (point x.val) (F i)) p = 0
    rw [← Orbit4.eval_bind]
    apply hi
    intro y
    rw [Orbit4.eval_bind]
    simp only [hF]
    exact hp _ y.val.2.property
  choose f h using some
  have he (x : G) (i) : eval (point x.val) (F i) = point (f x).val i := (congrFun (h x) i).symm
  have hj (y : J) : f y.val.1 = y.val.2 :=
    eq_of_point (fun i => (he y.val.1 i).symm.trans (hF y i))
  have h1 : f 1 = 1 := hj 1
  have aux (y : J) (x : G) : f (y.val.1*x) = y.val.2 * f x := by
    apply eq_of_point
    intro i
    have a (u : G) : eval (point u.val) (bind₁ (left y.val.1.val) (F i)) =
        point (f (y.val.1*u)).val i := by
      rw [shift]
      exact he (y.val.1*u) i
    have b (u : G) : eval (point u.val) (bind₁ F (left y.val.2.val i)) =
        point (y.val.2*f u).val i := by
      rw [Orbit4.eval_bind]
      simp only [he]
      exact left_eval y.val.2.val (f u).val i
    rw [← a x,← b x]
    apply equalizer hi
    intro z
    rw [a z.val.1,b z.val.1,hj z,show f (y.val.1*z.val.1) = y.val.2*z.val.2 from hj (y*z)]

  have hm (x z : G) : f (x*z) = f x * f z := by
    apply eq_of_point
    intro i
    have a (u : G) : eval (point u.val) (PinDense.right z.val (F i)) =
        point (f (u*z)).val i := by
      change PinDense.ev (PinDense.right z.val (F i)) u.val = _
      rw [PinDense.ev_right]
      exact he (u*z) i
    have b (u : G) : eval (point u.val) (bind₁ F (PinDense.right (f z).val (MvPolynomial.X i))) =
        point (f u*f z).val i := by
      rw [Orbit4.eval_bind]
      simp only [he]
      change PinDense.ev (PinDense.right (f z).val (MvPolynomial.X i)) (f u).val = _
      rw [PinDense.ev_right,PinDense.ev,eval_X]
      rfl
    rw [← a x,← b x]
    apply equalizer hi
    intro y
    rw [a y.val.1,b y.val.1,hj y,aux]
  exact ⟨{toFun := f, map_one' := h1, map_mul' := hm},F,he,hj⟩

end
end PinSpread





namespace PinRead
noncomputable section
open Orbit4 PinnedJet PinWord MvPolynomial
variable {K A : Type} [Field K] {n : ℕ}

def Fr (X : A → (Sq K n)ˣ) (o : A) (f : A → K) :=
  ∃ p q : MP K n, eval (point (X o)) q ≠ 0 ∧
    ∀ a : A, eval (point (X a)) p = f a * eval (point (X a)) q

variable {X : A → (Sq K n)ˣ} {o : A} {f g : A → K}

theorem Fr.const (v : K) : Fr X o (fun _ => v) :=
  ⟨C v,1,by simp,fun a => by simp⟩

theorem Fr.coord (i : Idx n) : Fr X o (fun a => point (X a) i) :=
  ⟨MvPolynomial.X i,1,by simp,fun a => by simp⟩

theorem Fr.congr (h : Fr X o f) (he : ∀ a, f a = g a) : Fr X o g :=
  funext he ▸ h

theorem Fr.mul (hf : Fr X o f) (hg : Fr X o g) : Fr X o (fun a => f a*g a) := by
  obtain ⟨p,q,hq,hp⟩ := hf
  obtain ⟨r,s,hs,hr⟩ := hg
  refine ⟨p*r,q*s,by rw [map_mul];exact mul_ne_zero hq hs,?_⟩
  intro a
  rw [map_mul,hp,hr,map_mul]
  ring

theorem Fr.add (hf : Fr X o f) (hg : Fr X o g) : Fr X o (fun a => f a+g a) := by
  obtain ⟨p,q,hq,hp⟩ := hf
  obtain ⟨r,s,hs,hr⟩ := hg
  refine ⟨p*s+r*q,q*s,by rw [map_mul];exact mul_ne_zero hq hs,?_⟩
  intro a
  rw [map_add,map_mul,map_mul,hp,hr,map_mul]
  ring

theorem Fr.sub (hf : Fr X o f) (hg : Fr X o g) : Fr X o (fun a => f a-g a) :=
  (hf.add ((Fr.const (-1)).mul hg)).congr (fun _ => by ring)

theorem Fr.cancel (hf : Fr X o f) (he : f o ≠ 0)
    (hg : Fr X o (fun a => f a * g a)) : Fr X o g := by
  obtain ⟨p,q,hq,hp⟩ := hf
  obtain ⟨r,s,hs,hr⟩ := hg
  refine ⟨r*q,p*s,by rw [map_mul,hp];exact mul_ne_zero (mul_ne_zero he hq) hs,?_⟩
  intro a
  rw [map_mul,hr,map_mul,hp]
  ring

theorem Fr.inv (hf : Fr X o f) (he : f o ≠ 0) (h : ∀ a, f a ≠ 0) :
    Fr X o (fun a => (f a)⁻¹) :=
  hf.cancel he ((Fr.const 1).congr (fun a => (mul_inv_cancel₀ (h a)).symm))

theorem Fr.sum {ι : Type} (S : Finset ι) {F : ι → A → K} (h : ∀ i, Fr X o (F i)) :
    Fr X o (fun a => ∑ i ∈ S, F i a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Fr.const (X := X) (o := o) 0)
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem Fr.poly {ι : Type} (P : MvPolynomial ι K) {y : A → ι → K}
    (h : ∀ i, Fr X o (fun a => y a i)) : Fr X o (fun a => eval (y a) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (Fr.const (X := X) (o := o) c)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,eval_X] using hp.mul (h i)

variable {w : Fin n → ℤ} {L R : A → Arr n K} {D : A → Fin n → K}

def piece (X : A → (Sq K n)ˣ) (o : A) (L R : A → Arr n K) (D : A → Fin n → K)
    (i : Fin n) :=
  Fr X o (fun a => D a i) ∧
  (∀ j, Fr X o (fun a => L a j i)) ∧ ∀ j, Fr X o (fun a => R a j i)

set_option maxHeartbeats 800000 in
theorem pieces (hl : ∀ a, tri w (L a)) (hr : ∀ a, tri w (R a))
    (hd : ∀ i, D o i ≠ 0) (S : Finset (Fin n))
    (hf : ∀ i j, Fr X o (fun a => form S (L a) (R a) (D a) i j))
    (b : Fin n) (hb : b ∈ S) : piece X o L R D b := by
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S w ⟨b,hb⟩
  have hm : least w S i := ⟨hi,hmin⟩
  have hD : Fr X o (fun a => D a i) := by
    refine (hf i i).congr ?_
    intro a
    rw [first_row hm (hl a),(hr a).1,mul_one]
  have hL (j : Fin n) : Fr X o (fun a => L a j i) := by
    refine hD.cancel (hd i) ((hf j i).congr ?_)
    intro a
    rw [first_col hm (hr a),mul_comm]
  have hR (j : Fin n) : Fr X o (fun a => R a j i) := by
    refine hD.cancel (hd i) ((hf i j).congr ?_)
    intro a
    rw [first_row hm (hl a)]
  by_cases he : b = i
  · subst b
    exact ⟨hD,hL,hR⟩
  refine pieces hl hr hd (S.erase i) ?_ b (Finset.mem_erase.mpr ⟨he,hb⟩)
  intro j l
  refine ((hf j l).sub (((hL j).mul hD).mul (hR l))).congr ?_
  intro a
  have heq : L a j i * D a i * R a l i + form (S.erase i) (L a) (R a) (D a) j l =
      form S (L a) (R a) (D a) j l := Finset.add_sum_erase S (fun x => L a j x * D a x * R a l x) hi
  rw [← heq,add_sub_cancel_left]
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hi


variable {B Y Z : A → (Sq K n)ˣ}

def MapFr (X : A → (Sq K n)ˣ) (o : A) (Y : A → (Sq K n)ˣ) :=
  ∀ i, Fr X o (fun a => point (Y a) i)

theorem MapFr.mul (hy : MapFr X o Y) (hz : MapFr X o Z) :
    MapFr X o (fun a => Y a * Z a) := by
  rintro ⟨b,i,j⟩
  cases b
  · refine (Fr.sum Finset.univ (F := fun l a => (Z a).inv i l * (Y a).inv l j)
      (fun l => (hz (false,i,l)).mul (hy (false,l,j)))).congr ?_
    intro a
    change _ = ((Z a).inv * (Y a).inv) i j
    rw [Matrix.mul_apply]
  · refine (Fr.sum Finset.univ (F := fun l a => (Y a).val i l * (Z a).val l j)
      (fun l => (hy (true,i,l)).mul (hz (true,l,j)))).congr ?_
    intro a
    change _ = ((Y a).val * (Z a).val) i j
    rw [Matrix.mul_apply]

def MatFr (X : A → (Sq K n)ˣ) (o : A) (Y : A → (Sq K n)ˣ) :=
  ∀ i j, Fr X o (fun a => (Y a).val i j)

theorem mat_read {M : A → (Sq K n)ˣ} (hM : MatFr X o M)
    (hm : ∀ a, M a = Y a * B a * Z a)
    (hy : ∀ a, tri w (fun i j => (Y a).val i j))
    (hz : ∀ a, tri w (fun i j => (Z a).val j i))
    (hb : ∀ a, (B a).val = Matrix.diagonal (fun i => (B a).val i i))
    (hd : ∀ i, (B o).val i i ≠ 0) :
    MatFr X o Y ∧ MatFr X o B ∧ MatFr X o Z := by
  let d : A → Fin n → K := fun a i => (B a).val i i
  let l : A → Arr n K := fun a i j => (Y a).val i j
  let r : A → Arr n K := fun a i j => (Z a).val j i
  have hform (i j) : Fr X o (fun a => form Finset.univ (l a) (r a) (d a) i j) := by
    refine (hM i j).congr ?_
    intro a
    rw [hm,Units.val_mul,Units.val_mul,hb,Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,form,l,d,r]
  have h := pieces (L := l) (R := r) (D := d) hy hz hd Finset.univ hform
  refine ⟨fun i j => (h _ (Finset.mem_univ j)).2.1 i,?_,fun i j => (h _ (Finset.mem_univ i)).2.2 j⟩
  intro i j
  by_cases e : i = j
  · subst j
    exact (h _ (Finset.mem_univ i)).1
  · refine (Fr.const 0).congr ?_
    intro a
    rw [hb,Matrix.diagonal_apply_ne _ e]

theorem both (hy : MatFr X o Y) (hy' : MatFr X o (fun a => (Y a)⁻¹)) :
    MapFr X o Y := by
  rintro ⟨b,i,j⟩
  cases b
  · exact hy' i j
  · exact hy i j

theorem read_factors
    (hm : ∀ a, X a = Y a * B a * Z a)
    (hy : ∀ a, tri w (fun i j => (Y a).val i j))
    (hz : ∀ a, tri w (fun i j => (Z a).val j i))
    (hyi : ∀ a, tri (-w) (fun i j => (Y a).inv j i))
    (hzi : ∀ a, tri (-w) (fun i j => (Z a).inv i j))
    (hb : ∀ a, (B a).val = Matrix.diagonal (fun i => (B a).val i i))
    (hbi : ∀ a, (B a).inv = Matrix.diagonal (fun i => (B a).inv i i))
    (ho : B o = 1) :
    MapFr X o Y ∧ MapFr X o B ∧ MapFr X o Z := by
  have hf : MatFr X o X := fun i j => Fr.coord (true,i,j)
  have hi : MatFr X o (fun a => (X a)⁻¹) := fun i j => Fr.coord (false,i,j)
  obtain ⟨a,b,c⟩ := mat_read hf hm hy hz hb (by simp [ho])
  obtain ⟨c',b',a'⟩ := mat_read (B := fun a => (B a)⁻¹) (Y := fun a => (Z a)⁻¹)
    (Z := fun a => (Y a)⁻¹) hi (by intro a; rw [hm,mul_inv_rev,mul_inv_rev,mul_assoc])
    hzi hyi hbi (by simp [ho])
  exact ⟨both a a',both b b',both c c'⟩

end
end PinRead





namespace PinPair
noncomputable section
open Orbit4 PinnedJet PinBundle PinRigidity
open PinDense ResearchSupport.Defs.Ramanujan.PinOnlyC3 MvPolynomial
variable {k : Type} [Field k] {n r : ℕ} {G : Subgroup (Sq k n)ˣ}
    {w : Fin n → Xr r} {R : Finset (Xr r × Xr r)} {Δ : Finset (Xr r)}
    {B C : LAut r} {h : Xr r}
    {U V : Xr r → k → G} {b : Xr r → kˣ → G} {c : Xr r → Xr r}

def conjCoords (u : MatGroup n k) (a : MatrixSlot n) : Reg n k :=
  ∑ l, (∑ j, X (true,a.2.1,j) * MvPolynomial.C (entriesInv u (a.1,j,l))) *
    X (false,l,a.2.2)

lemma ev_conjCoords (u x : MatGroup n k) (a : MatrixSlot n) :
    ev (conjCoords u a) x = entriesInv (x * u * x⁻¹) a := by
  rcases a with ⟨b,i,j⟩
  have he : (x*u*x⁻¹)⁻¹ = x*u⁻¹*x⁻¹ := by simp only [mul_inv_rev,inv_inv,mul_assoc]
  cases b <;> simp only [conjCoords,ev,entriesInv,map_sum,map_mul,eval_X,eval_C,
    Bool.false_eq_true,ite_false,ite_true,he,Units.val_mul,Matrix.mul_apply]

def byConj (u : MatGroup n k) (p : Reg n k) := bind₁ (conjCoords u) p

lemma ev_byConj (u x : MatGroup n k) (p : Reg n k) :
    ev (byConj u p) x = ev p (x * u * x⁻¹) := by
  unfold byConj ev
  rw [Orbit4.eval_bind]
  have h : (fun i => eval (entriesInv x) (conjCoords u i)) =
      entriesInv (x*u*x⁻¹) := funext (ev_conjCoords u x)
  rw [h]

def nilCoord (n : ℕ) (k : Type) [Field k] : Matrix (Fin n) (Fin n) (Reg n k) :=
  Matrix.of fun i j => X (true,i,j) - MvPolynomial.C ((1 : Sq k n) i j)

lemma ev_nil (x : MatGroup n k) (m : ℕ) (i j : Fin n) :
    ev ((nilCoord n k ^ m) i j) x = ((x.val - 1) ^ m) i j := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero,Matrix.one_apply]
    by_cases h : i = j <;> simp [ev,h]
  | succ m ih =>
    rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply]
    unfold ev
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_mul]
    have hh := ih i l
    unfold ev at hh
    rw [hh]
    simp [nilCoord,entriesInv]

/-- Density is a condition on regular functions, with no open subset as input. -/
def SndDense (J : Subgroup (G × G)) :=
  ∀ p : Reg n k, (∀ y : G, (∃ x, (x,y) ∈ J) → ev p y.val = 0) →
    ∀ y : G, ev p y.val = 0

def closedFiber (J : Subgroup (G × G)) : Subgroup G :=
  (PinDense.hull ((PinGraph.fiber J).map G.subtype)).comap G.subtype

theorem normal_closedFiber {J : Subgroup (G × G)} (hd : SndDense J) :
    (closedFiber J).Normal := by
  constructor
  intro z hz y
  change z.val ∈ PinDense.hull ((PinGraph.fiber J).map G.subtype) at hz
  change (y.val * z.val * y.val⁻¹) ∈ PinDense.hull ((PinGraph.fiber J).map G.subtype)
  intro p hp
  rw [← ev_right,← ev_left]
  apply hz
  rintro _ ⟨u,hu,rfl⟩
  rw [ev_left,ev_right]
  change ev p (y.val * u.val * y.val⁻¹) = 0
  rw [← ev_byConj]
  apply hd
  rintro g ⟨x,hx⟩
  rw [ev_byConj]
  have he : ((1 : G),g*u*g⁻¹) ∈ J := by
    change ((1 : G),u) ∈ J at hu
    simpa using J.mul_mem (J.mul_mem hx hu) (J.inv_mem hx)
  exact hp _ ⟨g*u*g⁻¹,he,rfl⟩

theorem closedFiber_unipotent {J : Subgroup (G × G)}
    (hu : ∀ y : G, (1,y) ∈ J → (y.val.val-1)^n = 0) :
    ∀ z ∈ closedFiber J, (z.val.val-1)^n = 0 := by
  intro z hz
  change z.val ∈ PinDense.hull ((PinGraph.fiber J).map G.subtype) at hz
  ext i j
  rw [Matrix.zero_apply,← ev_nil]
  apply hz
  rintro _ ⟨y,hy,rfl⟩
  rw [ev_nil]
  change ((y.val.val - 1)^n) i j = 0
  rw [hu y hy,Matrix.zero_apply]

theorem fiber_trivial_of_dense (hg : Model G w R) {J : Subgroup (G × G)}
    (hd : SndDense J) (hu : ∀ y : G, (1,y) ∈ J → (y.val.val-1)^n = 0) :
    PinGraph.fiber J = ⊥ := by
  have h := hg.2.2.1 (closedFiber J) (normal_closedFiber hd) (closedFiber_unipotent hu)
  apply le_bot_iff.mp
  rw [← h]
  intro y hy
  exact PinDense.le_hull _ (show y.val ∈ (PinGraph.fiber J).map G.subtype from ⟨y,hy,rfl⟩)

theorem PairedFamily.trivial_of_dense [IsAlgClosed k] (S : PairedFamily w R Δ U V b c) (hg : Model G w R)
    (hBC : ∀ x y, PinCheck.dot (B x) (C y) = PinCheck.dot x y)
    (hR : ∀ x y, (x,y) ∈ R → (B x,C y) ∈ R)
    (hs : ∀ x ∈ Δ, B x ∈ Δ) (h : Xr r) (hpos : ∀ x ∈ Δ, 0 < PinCheck.dot x h)
    (hd : SndDense (J G w Δ B U V)) : PinGraph.fiber (J G w Δ B U V) = ⊥ :=
  fiber_trivial_of_dense hg hd (S.unipotent hg hBC hR hs h hpos)


def GeneratorDense (w : Fin n → Xr r) (Δ : Finset (Xr r))
    (U V : Xr r → k → G) :=
  ∀ P : MP k n, (∀ m ∈ Subgroup.closure (generators (TSet G w) Δ U V),
      MvPolynomial.eval (point m.val) P = 0) → ∀ m : G, MvPolynomial.eval (point m.val) P = 0

theorem snd_dense_of_generators (hg : Model G w R)
    (hs : ∀ x ∈ Δ, B x ∈ Δ) (hd : GeneratorDense w Δ U V) :
    SndDense (J G w Δ B U V) := by
  classical
  let F : ↥Δ → ↥Δ := fun x => ⟨B x.val,hs _ x.property⟩
  have hinj : Function.Injective F := fun x y h => Subtype.ext (B.injective (congrArg Subtype.val h))
  have hsurj := Finite.surjective_of_injective hinj
  have hle : Subgroup.closure (generators (TSet G w) Δ U V) ≤
      (J G w Δ B U V).map (sndP G) := by
    apply (Subgroup.closure_le _).mpr
    rintro m (⟨t,ht⟩|⟨x,hx,s,h⟩)
    · obtain ⟨u,hu⟩ := torus_second hg B ht
      exact ⟨(u,m),Subgroup.subset_closure (Or.inl hu),rfl⟩
    · obtain ⟨i,hi⟩ := hsurj ⟨x,hx⟩
      have he : B i.val = x := congrArg Subtype.val hi
      rcases h with rfl|rfl
      · refine ⟨pairCurves Δ B U i s,Subgroup.subset_closure (Or.inr (Or.inl ⟨i,s,rfl⟩)),?_⟩
        change U (B i.val) s = _
        rw [he]
      · refine ⟨pairCurves Δ B V i s,Subgroup.subset_closure (Or.inr (Or.inr ⟨i,s,rfl⟩)),?_⟩
        change V (B i.val) s = _
        rw [he]
  intro p hp
  apply hd p
  intro y hy
  obtain ⟨⟨x,z⟩,hx,hz⟩ := hle hy
  change z = y at hz
  exact hp y ⟨x,hz ▸ hx⟩

theorem PairedFamily.trivial_of_generators [IsAlgClosed k] (S : PairedFamily w R Δ U V b c) (hg : Model G w R)
    (hBC : ∀ x y, PinCheck.dot (B x) (C y) = PinCheck.dot x y)
    (hR : ∀ x y, (x,y) ∈ R → (B x,C y) ∈ R)
    (hs : ∀ x ∈ Δ, B x ∈ Δ) (h : Xr r) (hpos : ∀ x ∈ Δ, 0 < PinCheck.dot x h)
    (hd : GeneratorDense w Δ U V) : PinGraph.fiber (J G w Δ B U V) = ⊥ :=
  S.trivial_of_dense hg hBC hR hs h hpos (snd_dense_of_generators hg hs hd)


lemma torus_first (hg : Model G w R) (B : LAut r) {t : Fin r → kˣ} {g : G}
    (ht : g.val.val = tor w t) :
    ∃ y : G, (g,y) ∈ pairedT G w B ∧ y.val.val = tor (fun i => B⁻¹ (w i)) t := by
  obtain ⟨z,hz,he⟩ := hg.2.2.2.2.1 (pushT B⁻¹ t)
  rw [push_tor] at he
  exact ⟨⟨z,hz⟩,⟨t,ht,he⟩,he⟩

theorem fst_dense_of_generators (hg : Model G w R) (B : LAut r) (hd : GeneratorDense w Δ U V) :
    ∀ p : MP k n, (∀ y : J G w Δ B U V, MvPolynomial.eval (point y.val.1.val) p = 0) →
      ∀ x : G, MvPolynomial.eval (point x.val) p = 0 := by
  have hle : Subgroup.closure (generators (TSet G w) Δ U V) ≤
      (J G w Δ B U V).map (fstP G) := by
    apply (Subgroup.closure_le _).mpr
    rintro m (⟨t,ht⟩|⟨x,hx,s,h⟩)
    · obtain ⟨u,hu,_⟩ := torus_first hg B ht
      exact ⟨(m,u),Subgroup.subset_closure (Or.inl hu),rfl⟩
    · let i : ↥Δ := ⟨x,hx⟩
      rcases h with rfl|rfl
      · exact ⟨pairCurves Δ B U i s,
          Subgroup.subset_closure (Or.inr (Or.inl ⟨i,s,rfl⟩)),rfl⟩
      · exact ⟨pairCurves Δ B V i s,
          Subgroup.subset_closure (Or.inr (Or.inr ⟨i,s,rfl⟩)),rfl⟩
  intro p hp
  apply hd p
  intro x hx
  obtain ⟨z,hz,rfl⟩ := hle hx
  exact hp ⟨z,hz⟩


end
end PinPair
