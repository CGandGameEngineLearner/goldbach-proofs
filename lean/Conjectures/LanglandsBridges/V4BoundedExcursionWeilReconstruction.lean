import Mathlib
import Conjectures.LanglandsBridges.V4TwistedWeilCompleteSemisimplification
open TwW MvPolynomial
namespace ByW
noncomputable section
variable {k : Type} [Field k] {n m r : ℕ} {H L : Subgroup (Mat k n)ˣ}
open Exc1198 (A I Fn Tu coord point readP readP_apply mem_I mem_A toA)
abbrev U (k : Type) [Field k] (n : ℕ) := (Mat k n)ˣ
abbrev Id (n m : ℕ) := Fin m × Bool × I2 n
def coor (x : Fin m → U k n) (i : Id n m) := dbl (x i.1) i.2
def func (p : MvPolynomial (Id n m) k) (x : Tu L m) := eval (coor (fun i => (x i).val)) p
def front (x : Tu L m) (P : Fin m → U k n) (i : Fin m) := (x i).val * P i
def values (x : Tu L m) (P : Fin m → U k n) (i : Fin m) := (front x P i).val
def reg (P : Fin m → U k n) (f : Fn L m) :=
  (∃ p, ∀ x, f x = func p x) ∧ ∀ (a : L) (x y : Tu L m),
    (∀ i, front y P i = a.val * front x P i * a.val⁻¹) → f y = f x
structure Context (H L : Subgroup (Mat k n)ˣ) : Prop where
  lc : Closed L
  he : Closed H
  hr : Red H
  le : L ≤ H
  hn : (L.subgroupOf H).Normal
  fi : (L.subgroupOf H).FiniteIndex
variable (c : Context H L) (p : Fin m → H)
def shift (x : Tu L m) : Tu H m := fun i => ⟨(x i).val * (p i).val,
  H.mul_mem (c.le (x i).property) (p i).property⟩
def pp (p : Fin m → H) := fun i => (p i).val

lemma polyShift (s : Fin m → U k n) (q : MvPolynomial (Id n m) k) :
    ∃ w : MvPolynomial (Id n m) k, ∀ x : Tu L m,
      eval (coor (front x s)) q = func w x := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨C a,by simp [func]⟩
  | add a b ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨u+v,by intro x;rw [map_add,hu,hv];simp [func]⟩
  | mul_X a i ha =>
    obtain ⟨u,hu⟩ := ha
    rcases i with ⟨i,b,j,l⟩
    cases b
    · refine ⟨u * ∑ t, C ((s i).inv j t) * X (i,false,t,l),fun x => ?_⟩
      rw [map_mul,hu,eval_X]
      simp [func,coor,dbl,ent,front,Matrix.mul_apply]
    · refine ⟨u * ∑ t, X (i,true,j,t) * C ((s i).val t l),fun x => ?_⟩
      rw [map_mul,hu,eval_X]
      simp [func,coor,dbl,ent,front,Matrix.mul_apply]

lemma fnPoly (f : Fn L m) : f ∈ A L m ↔ ∃ v, ∀ x, f x = func v x := by
  rw [mem_A]
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨rename (fun t => (t.2.1,t.1,t.2.2)) q,fun x => ?_⟩
    rw [func,eval_rename,hq]
    congr 1;apply congrArg eval
    funext i
    rcases i with ⟨b,i,j,l⟩
    cases b <;> rfl
  rintro ⟨q,hq⟩
  refine ⟨rename (fun t => (t.2.1,t.1,t.2.2)) q,fun x => ?_⟩
  rw [eval_rename,hq,func]
  congr 1;apply congrArg eval
  funext i
  rcases i with ⟨i,b,j,l⟩
  cases b <;> rfl
lemma restr (f : I H m L) : reg (pp p) (f.val ∘ shift c p) := by
  obtain ⟨a,b⟩ := (mem_I _ _ _ _).mp f.property
  obtain ⟨q,hq⟩ := (fnPoly _).mp a
  obtain ⟨u,hu⟩ := polyShift (L:=L) (pp p) q
  refine ⟨⟨u,fun x => (hq _).trans (hu x)⟩,?_⟩
  intro g x y he
  let z : L.subgroupOf H := ⟨⟨g.val,c.le g.property⟩,g.property⟩
  have ex : shift c p y = fun i => z.val * shift c p x i * z.val⁻¹ :=
    funext fun i => Subtype.ext (he i)
  rw [Function.comp_apply,ex]
  have eq := congrFun (b z⁻¹) (shift c p x)
  simp only [Exc1198.τ,MonoidHom.coe_mk,OneHom.coe_mk,LinearMap.coe_mk,
    AddHom.coe_mk,Subgroup.coe_inv,inv_inv] at eq
  exact eq

lemma lifted (t : Id n m) :
    ∃ a : A H m, ∀ x : Tu L m, a.val (shift c p x) = coor (fun i => (x i).val) t := by
  obtain ⟨u,hu⟩ := polyShift (L:=H) (fun i => (p i).val⁻¹) (X t)
  refine ⟨⟨func u,(fnPoly _).mpr ⟨u,fun _ => rfl⟩⟩,fun x => ?_⟩
  change func u (shift c p x) = _
  have eq : front (shift c p x) (fun i => (p i).val⁻¹) = fun i => (x i).val :=
    funext fun i => mul_inv_cancel_right _ _
  rw [←hu,eval_X,eq]

lemma liftMap : ∃ π : MvPolynomial (Id n m) k →ₐ[k] A H m,
    ∀ f x, (π f).val (shift c p x) = func f x := by
  choose g hg using lifted c p
  refine ⟨aeval g,?_⟩
  intro q x
  induction q using MvPolynomial.induction_on with
  | C a => rw [aeval_C,func,eval_C];rfl
  | add a b ha hb =>
    rw [map_add]
    exact (congrArg₂ (· + ·) ha hb).trans (map_add (eval _) a b).symm
  | mul_X a i ha =>
    rw [map_mul,aeval_X,func,map_mul,eval_X]
    exact congrArg₂ (· * ·) ha (hg i x)

lemma rotated (x : Tu L m) (g : L.subgroupOf H) :
    ∃ y : Tu L m, shift c p y = (fun i => g.val * shift c p x i * g.val⁻¹) := by
  have hn (i) : (p i).val ∈ Subgroup.normalizer (L : Set (U k n)) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer c.le).mp c.hn (p i).property
  let y : Tu L m := fun i => ⟨g.val.val * (x i).val * ((p i).val * (g.val.val)⁻¹ * (p i).val⁻¹),
    L.mul_mem (L.mul_mem g.property (x i).property) ((Subgroup.mem_normalizer_iff.mp
      (hn i) _).mp (L.inv_mem g.property))⟩
  refine ⟨y,funext fun i => Subtype.ext ?_⟩
  change _ * (p i).val = g.val.val * ((x i).val * (p i).val) * g.val.val⁻¹
  dsimp [y]
  group

variable (R : A H m →ₗ[k] I H m L)
def Pres := ∀ W : Submodule k (Fn H m),
  (∀ h : L.subgroupOf H, ∀ x ∈ W, Exc1198.τ H m h.val x ∈ W) →
  ∀ x : A H m, x.val ∈ W → (R x).val ∈ W
lemma vanish (hr : Pres R) (x : Tu H m) (f : A H m)
    (hf : ∀ g : L.subgroupOf H, f.val (fun i => g.val * x i * g.val⁻¹) = 0) :
    (R f).val x = 0 := by
  let W : Submodule k (Fn H m) := Submodule.ofLinearComb
    {a | ∀ g : L.subgroupOf H, a (fun i => g.val*x i*g.val⁻¹)=0}
    ⟨0,fun _ => rfl⟩ (by
      intro a ha b hb s t g
      rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,ha g,hb g,smul_zero,smul_zero,add_zero])
  have inv : ∀ h : L.subgroupOf H, ∀ a ∈ W, Exc1198.τ H m h.val a ∈ W := by
    intro h a ha g
    change a (fun i => h.val⁻¹*(g.val*x i*g.val⁻¹)*h.val)=0
    simpa only [Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev,inv_inv,mul_assoc] using ha (h⁻¹*g)
  have e := hr W inv f hf (1:L.subgroupOf H)
  simpa only [Subgroup.coe_one,one_mul,mul_one,inv_one] using e

lemma rmult (hr : Pres R) (a : A H m) (h : reg (pp p) (a.val ∘ shift c p)) (b : A H m) :
    (R (a*b)).val ∘ shift c p = (a.val ∘ shift c p) * ((R b).val ∘ shift c p) := by
  funext x
  let u := shift c p x
  have e := vanish R hr u (a*b - (a.val u) • b) fun g => by
    obtain ⟨y,hy⟩ := rotated c p x g
    have h' : a.val (shift c p y) = a.val u := h.2 ⟨g.val.val,g.property⟩ x y
      fun i => congrArg Subtype.val (congrFun hy i)
    change a.val _ * b.val _ - a.val u * b.val _ = 0
    dsimp only [u] at *
    rw [←hy,h',sub_self]
  rw [map_sub,map_smul] at e
  exact sub_eq_zero.mp e


def AlgC (P : Fin m → U k n) (E : Fn L m → k) :=
  (∀ a, E (fun _ => a) = a) ∧ ∀ f g, reg P f → reg P g →
    E (f+g)= E f + E g ∧ E (f*g) = E f*E g

include c in
set_option maxHeartbeats 1200000 in
lemma minimalpt [IsAlgClosed k] (hr : Pres R) (h1 : R 1 = 1)
    (E : Fn L m → k) (hE : AlgC (pp p) E) :
    ∃ x : Tu L m, ∀ f, reg (pp p) f → E f = f x := by
  obtain ⟨π,hπ⟩ := liftMap c p
  let B := fun a : A H m => (R a).val ∘ shift c p
  have regB (a) : reg (pp p) (B a) := restr c p _
  have add (a b) : E (B (a+b)) = E (B a) + E (B b) := by
    rw [←(hE.2 _ _ (regB a) (regB b)).1]
    unfold B
    rw [map_add];rfl
  have z : E (B 0)=0 := by unfold B;rw [map_zero];exact hE.1 0
  let J : Ideal (MvPolynomial (Id n m) k) :=
    ⟨⟨⟨{q | ∀ a : A H m, E (B (π q * a)) = 0},by
        intro x y hx hy a
        change E (B (π (x+y)*a)) = 0
        rw [map_add,add_mul,add,hx a,hy a,add_zero]⟩,
      by intro a;rw [map_zero,zero_mul,z]⟩,
      by intro x y hy a
         rw [smul_eq_mul,map_mul,mul_comm (π x),mul_assoc]
         exact hy _⟩
  have ne : J≠⊤ := by
    intro he
    have h := (J.eq_top_iff_one.mp he)
    have q : E (B (π 1 * 1))=0 := h 1
    rw [map_one,one_mul] at q
    unfold B at q;rw [h1] at q
    exact one_ne_zero ((hE.1 1).symm.trans q)
  have zeroes (q) (h : ∀ x : Tu L m, func q x = 0) : q∈J := by
    intro a
    have he : B (π q * a) = 0 := by
      funext x
      apply vanish R hr
      intro g
      obtain ⟨y,hy⟩ := rotated c p x g
      rw [←hy]
      change (π q).val _ * a.val _ = 0
      rw [hπ,h,zero_mul]
    rw [he]
    exact hE.1 0
  obtain ⟨v,hv⟩ := Exc1198.proper_pt ne
  let j := fun t : Exc1198.Idx n m => (t.2.1,t.1,t.2.2)
  obtain ⟨x,hx⟩ := Exc1198.coordClosed L m c.lc (v ∘ j) (by
    intro q hq
    rw [←eval_rename]
    apply hv
    apply zeroes
    intro t
    rw [func,eval_rename]
    have hh : (coor fun i => (t i).val) ∘ j = point L m t := by
      funext i;rcases i with ⟨b,i,a,l⟩;cases b <;> rfl
    rw [hh,hq])
  have ex : coor (fun i => (x i).val) = v := by
    funext i
    rcases i with ⟨i,b,s,t⟩
    cases b
    · exact congrFun hx (false,i,s,t)
    · exact congrFun hx (true,i,s,t)
  refine ⟨x,fun f hf => ?_⟩
  obtain ⟨q,hq⟩ := hf.1
  have eq : (π q).val ∘ shift c p = f := funext fun t => (hπ q t).trans (hq t).symm
  have hreg : reg (pp p) ((π q).val ∘ shift c p) := eq.symm ▸ hf
  have sub : q-C (E f) ∈ J := by
    intro a
    let u := π (q-C (E f))*a
    let w := π (C (E f))*a
    have he : u+w=π q*a := by simp only [u,w,map_sub,sub_mul,sub_add_cancel]
    have h' := add u w
    have e : B (π q * a)=f * B a := (rmult c p R hr _ hreg a).trans (by rw [eq])
    have w' : B w = (fun _ => E f) * B a := by
      unfold w B
      rw [show π (C (E f)) = algebraMap k (A H m) (E f) from π.commutes _,
        ←Algebra.smul_def,map_smul]
      rfl
    rw [he,e,(hE.2 _ _ hf (regB a)).2,w'] at h'
    have rg : reg (pp p) (fun _ : Tu L m => E f) :=
      ⟨⟨C (E f),fun t => (eval_C _).symm⟩,fun _ _ _ _ => rfl⟩
    rw [(hE.2 _ _ rg (regB a)).2,hE.1] at h'
    exact (add_eq_right.mp h'.symm)
  have he := hv _ sub
  rw [map_sub,eval_C,sub_eq_zero] at he
  rw [hq,func,ex,he]

open ExcMinimal (mat cl)
def Good (a : Fin m → Mat k n) :=
  let S := Algebra.adjoin k (Set.range a)
  ∀ x ∈ S, (∀ y ∈ S, Matrix.trace (x*y)=0) → x=0
include c in
lemma regEq {x y : Tu L m} (h : cl L (values x (pp p)) (values y (pp p)))
    (f : Fn L m) (hf : reg (pp p) f) : f y = f x := by
  obtain ⟨π,hπ⟩ := liftMap c p
  obtain ⟨q,hq⟩ := hf.1
  obtain ⟨v,hv⟩ := (mem_A _).mp (π q).property
  have e (z : Tu L m) : eval (ExcMinimal.arr (shift c p z)) v = f z :=
    (hv _).symm.trans ((hπ q _).trans (hq _).symm)
  rw [←e y,←e x]
  refine ExcMinimal.value c.le (x:=shift c p x) (y:=shift c p y) h v ?_
  intro g
  let u : L.subgroupOf H := ⟨⟨g.val,c.le g.property⟩,g.property⟩
  obtain ⟨z,hz⟩ := rotated c p x u
  have hm : ExcMinimal.move c.le g (shift c p x) = shift c p z := hz.symm
  rw [hm,e,e]
  exact hf.2 g x z (fun i => congrArg Subtype.val (congrFun hz i))

variable [IsAlgClosed k] [CharZero k]
include c in
lemma closept (x : Tu L m) : ∃ y : Tu L m, Good (values y (pp p)) ∧
    cl L (values x (pp p)) (values y (pp p)) := by
  obtain ⟨B,hb,hm⟩ := ExcMinimal.maximal (mat (shift c p x)) L
  obtain ⟨u,rfl⟩ := ExcMinimal.lift c.he c.le hb
  have h (i : Fin m) : (u i).val * (p i).val⁻¹ ∈ L := by
    have hn : (shift c p x i).val ∈ Subgroup.normalizer (L : Set (U k n)) :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer c.le).mp c.hn (shift c p x i).property
    have rep : Rep L (mat (shift c p x)) (mat u) (shift c p x i).val.val (u i).val.val :=
      ⟨ExcMinimal.Z k n i,ExcMinimal.evZ _ _,fun _ => ExcMinimal.evZ _ _⟩
    have q := L.mul_mem (rep.coset hb c.lc hn) (x i).property
    change (u i).val * ((x i).val * (p i).val)⁻¹ * (x i).val ∈ L at q
    simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one] using q
  let y : Tu L m := fun i => ⟨_,h i⟩
  have ey : values y (pp p) = mat u := funext fun i =>
    congrArg Units.val (inv_mul_cancel_right (u i).val (p i).val)
  refine ⟨y,?_⟩
  rw [ey]
  refine ⟨?_,hb⟩
  obtain ⟨q,hq,hp⟩ := OCB.main OrbitChev.prin k n m H c.he u L c.le c.lc
  exact Assemble1183.all AscGlue.ascent k n m H c.he c.hr u L c.le c.hn c.fi c.lc
    (ExcMinimal.orbitClosed L (mat u) hm q hq hp)

include c in
theorem real (E : Fn L m → k) (h : AlgC (pp p) E) :
    ∃ x : Tu L m, Good (values x (pp p)) ∧ ∀ f, reg (pp p) f → E f = f x := by
  obtain ⟨r,h1,_,hp⟩ := Exc1198.reynolds H m L c.hn (Exc1198.hsplit H m c.he c.hr)
  obtain ⟨x,hx⟩ := minimalpt c p r hp h1 E h
  obtain ⟨y,hy,hu⟩ := closept c p x
  exact ⟨y,hy,fun f hf => (hx f hf).trans (regEq c p hu f hf).symm⟩
include c in
lemma shut (x : Tu L m) (h : Good (values x (pp p))) :
    Exc1198.Closed H m L (shift c p x) := by
  obtain ⟨a,b⟩ := Crit1197.all AscGlue.ascent ODesc.descent k n m H c.he c.hr
    (shift c p x) L c.le c.hn c.fi c.lc
  exact a.mpr (b.mpr h)
include c in
lemma same {x y : Tu L m} (hx : Good (values x (pp p))) (hy : Good (values y (pp p)))
    (he : ∀ f, reg (pp p) f → f x = f y) :
    ∃ g : L, ∀ i, values y (pp p) i = cj g.val (values x (pp p) i) := by
  obtain ⟨r,h1,_,hp⟩ := Exc1198.reynolds H m L c.hn (Exc1198.hsplit H m c.he c.hr)
  obtain ⟨u,hu⟩ := Exc1198.unique H m L c.le r h1 hp _ _ (shut c p x hx) (shut c p y hy)
    fun f => he _ (restr c p f)
  exact ⟨⟨u.val.val,u.property⟩,fun i => congrArg (fun z : H => z.val.val) (hu i)⟩

variable {Γ : Type} [Group Γ]
section gram
variable (tr : Γ → k)
def row (a : Fin m → Γ) (u : Fin m → k) (g : Γ) : k := ∑ i, u i * tr (a i*g)
def nd (a : Fin m → Γ) := ∀ u, (∀ i, row tr a u (a i)=0) → u=0
lemma rows {a : Fin m → Γ} (ha : nd tr a) :
    ∃ q : Γ → Fin m → k, ∀ g j, row tr a (q g) (a j)=tr (g*a j) := by
  let F : (Fin m → k) →ₗ[k] (Fin m → k) :=
    { toFun := fun u i => row tr a u (a i)
      map_add' := fun u v => by ext; simp [row,add_mul,Finset.sum_add_distrib]
      map_smul' := fun r u => by ext; simp [row,mul_assoc,Finset.mul_sum] }
  have hs : Function.Surjective F := LinearMap.injective_iff_surjective.mp
    (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun u h => ha u (fun j => congrFun h j)))
  choose q hq using fun g => hs (fun i => tr (g*a i))
  exact ⟨q,fun g j => congrFun (hq g) j⟩

lemma factor (sym : ∀ a b, tr (a*b) = tr (b*a)) {a : Fin m → Γ} (ha : nd tr a)
    (one : ∀ g : Γ, ¬nd tr (Fin.cons (α:=fun _ => Γ) g a))
    (two : ∀ g h : Γ, ¬nd tr (Fin.cons (α:=fun _ => Γ) g (Fin.cons h a))) :
    ∃ q : Γ → Fin m → k, ∀ g h, row tr a (q g) h=tr (g*h) := by
  obtain ⟨q,hq⟩ := rows tr ha
  have rev (u : Fin m → k) (h : Γ) : (∑ i, q h i * row tr a u (a i)) = row tr a u h := by
    simp only [row, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [sym (a i) h,←hq, row, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [sym (a i) (a j)]; ring)
  have diag (g : Γ) : row tr a (q g) g=tr (g*g) := by
    have h := one g
    unfold nd at h
    push Not at h
    obtain ⟨u,hu,ne⟩ := h
    let v := fun i : Fin m => u i.succ
    have e (i : Fin (m+1)) : u 0 * tr (g*Fin.cons (α:=fun _ => Γ) g a i) +
       row tr a v (Fin.cons (α:=fun _ => Γ) g a i) = 0 := by
      simpa only [row,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] using hu i
    have h0 : u 0 * tr (g*g) + row tr a v g=0 := e 0
    have hs (i : Fin m) : u 0 * tr (g*a i) + row tr a v (a i)=0 := e i.succ
    have nz : u 0 ≠ 0 := by
      intro h'
      have hv := ha v (fun i => by simpa [h'] using hs i)
      apply ne
      exact funext (Fin.cases h' (fun i => congrFun hv i))
    have hv : u 0 * row tr a (q g) g + row tr a v g = 0 := by
      rw [←rev v g,row,Finset.mul_sum,←Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [sym (a i) g]
      linear_combination q g i * hs i
    exact mul_left_cancel₀ nz (add_right_cancel (hv.trans h0.symm))
  refine ⟨q,fun g h => ?_⟩
  by_contra fail
  have revgh : row tr a (q h) g = row tr a (q g) h := by
    rw [← rev (q h) g]
    simp_rw [hq]
    unfold row
    exact Finset.sum_congr rfl (fun i _ => by rw [sym h])
  have bad : row tr a (q h) g ≠ tr (h*g) := by rw [revgh,sym h]; exact fail
  have z := two g h
  unfold nd at z
  push Not at z
  obtain ⟨u,hu,ne⟩ := z
  let b : Fin (m+2) → Γ := Fin.cons g (Fin.cons h a)
  let x := u 0
  let y := u (Fin.succ (0 : Fin (m+1)))
  let v := fun i : Fin m => u i.succ.succ
  have e (i) : x * tr (g*b i) + (y * tr (h*b i) + row tr a v (b i)) = 0 := by
    have hz := hu i
    change (∑ k, u k * tr (b k*b i))=0 at hz
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at hz
    exact hz
  have eg : x * tr (g*g) + (y * tr (h*g) + row tr a v g)=0 := e 0
  have eh : x * tr (g*h) + (y * tr (h*h) + row tr a v h)=0 := e (Fin.succ (0:Fin (m+1)))
  have ei (i : Fin m) : x*tr (g*a i)+(y*tr (h*a i)+row tr a v (a i))=0 := e i.succ.succ
  have sum (z : Γ) : x*row tr a (q z) g + (y*row tr a (q z) h+row tr a v z)=0 := by
    rw [←rev v z,row,row,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [sym (a i) g,sym (a i) h]
    linear_combination q z i * ei i
  have hx : x=0 := by
    have v' := sum h
    rw [diag] at v'
    exact (mul_eq_zero.mp (show x * (row tr a (q h) g - tr (g*h))=0 by
      linear_combination v' - eh)).resolve_right (sub_ne_zero.mpr (by rw [revgh]; exact fail))
  have hy : y=0 := by
    have v' := sum g
    rw [diag] at v'
    exact (mul_eq_zero.mp (show y * (row tr a (q g) h - tr (h*g))=0 by
      linear_combination v' - eg)).resolve_right (sub_ne_zero.mpr (by rw [sym h];exact fail))
  have hv := ha v fun i => by simpa [hx,hy] using ei i
  exact ne (funext (Fin.cases hx (fun i => Fin.cases hy (fun j => congrFun hv j) i)))


def traces (a : Fin m → Γ) (X : Fin m → Mat k n) :=
  ∀ w : List (Fin m), w.length ≤ n^2+2 → Matrix.trace (w.map X).prod = tr (w.map a).prod
lemma pair {a : Fin m → Γ} {X : Fin m → Mat k n} (t : traces tr a X) (i j : Fin m) :
    Matrix.trace (X i * X j) = tr (a i*a j) := by simpa using t [i,j] (by simp)

lemma cap {a : Fin m → Γ} {X : Fin m → Mat k n} (t : traces tr a X) (h : nd tr a) : m ≤ n^2 := by
  have hi : LinearIndependent k X := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have he := h c (fun j => by
      have hv := congrArg (fun M : Mat k n => Matrix.trace (M * X j)) hc
      simpa only [Finset.sum_mul,Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,
        smul_eq_mul,pair tr t,zero_mul,Matrix.trace_zero,row] using hv)
    exact fun i => congrFun he i
  simpa [Mat,Module.finrank_matrix,pow_two] using hi.fintype_card_le_finrank

lemma basis (n : ℕ)
    (h : ∀ r, r ≤ n^2+2 → ∀ b : Fin r → Γ, ∃ X : Fin r → Mat k n, traces tr b X) :
    ∃ m, m ≤ n^2 ∧ ∃ a : Fin m → Γ, nd tr a ∧
      ∃ q : Γ → Fin m → k, ∀ g u, row tr a (q g) u = tr (g*u) := by
  classical
  have sy (x y : Γ) : tr (x*y)=tr (y*x) := by
    obtain ⟨X,hx⟩ := h 2 (by omega) ![x,y]
    exact (pair tr hx 0 1).symm.trans ((Matrix.trace_mul_comm _ _).trans (pair tr hx 1 0))
  let P := fun m => ∃ a : Fin m → Γ, nd tr a
  have p0 : P 0 := ⟨Fin.elim0,fun c _ => funext fun i => i.elim0⟩
  let m := Nat.findGreatest P (n^2+2)
  have pm : P m := Nat.findGreatest_spec (Nat.zero_le _) p0
  obtain ⟨a,ha⟩ := pm
  obtain ⟨X,hx⟩ := h m (Nat.findGreatest_le _) a
  have le := cap tr hx ha
  refine ⟨m,le,a,ha,factor tr sy ha ?_ ?_⟩
  · intro g hg
    exact Nat.findGreatest_is_greatest (show m < m + 1 by omega)
      (show m+1 ≤ n^2+2 by omega) (P:=P) ⟨_,hg⟩
  intro g u hg
  exact Nat.findGreatest_is_greatest (show m < m + 2 by omega)
    (show m+2 ≤ n^2+2 by omega) (P:=P) ⟨_,hg⟩
end gram

def words (X : Fin m → Mat k n) (s : ℕ) : Submodule k (Mat k n) :=
  Submodule.span k {z | ∃ w : List (Fin m), w.length ≤ s ∧ z=(w.map X).prod}
lemma wm (X : Fin m → Mat k n) : Monotone (words X) := by
  intro a b h
  apply Submodule.span_mono
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,hw.trans h,rfl⟩

lemma spanWords (X : Fin m → Mat k n) (x : Mat k n) (hx : x ∈ Algebra.adjoin k (Set.range X)) :
    x ∈ words X (n^2) := by
  obtain ⟨s,hs,eq⟩ : ∃ s ≤ n^2, words X s = words X (s+1) := by
    by_contra! h
    have lower (s : ℕ) (hs : s ≤ n^2+1) : s ≤ Module.finrank k (words X s) := by
      induction s with
      | zero => omega
      | succ s ih =>
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
          (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (wm X (Nat.le_succ s)) (h s (by omega)))))
    have hm := (lower _ le_rfl).trans (Submodule.finrank_le _)
    simp [Mat,Module.finrank_matrix,pow_two] at hm
  have hm (i) (y) (hy : y ∈ words X s) : X i * y ∈ words X s := by
    rw [eq]
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w,h,rfl⟩ := hy
      exact Submodule.subset_span ⟨i::w,by simpa,by simp⟩
    | zero => simp
    | add x y _ _ a b => rw [mul_add];exact add_mem a b
    | smul c x _ a => rw [Matrix.mul_smul];exact Submodule.smul_mem _ _ a
  have hx' : ∀ y ∈ words X s, x*y ∈ words X s := by
    induction hx using Algebra.adjoin_induction with
    | mem x h => obtain ⟨i,rfl⟩ := h;exact hm i
    | algebraMap r => intro y hy;rw [←Algebra.smul_def];exact Submodule.smul_mem _ _ hy
    | mul x y _ _ a b => intro z hz;rw [mul_assoc];exact a _ (b z hz)
    | add x y _ _ a b => intro z hz;rw [add_mul];exact add_mem (a z hz) (b z hz)
  have h1 : 1 ∈ words X s := Submodule.subset_span ⟨[],Nat.zero_le _,rfl⟩
  exact wm X hs (by simpa using hx' 1 h1)


def comb (b : Fin m → Mat k n) (u : Fin m → k) := ∑ i, u i • b i
lemma cmem (b : Fin m → Mat k n) (u : Fin m → k) :
    comb b u ∈ Algebra.adjoin k (Set.range b) :=
  Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _
    (Algebra.subset_adjoin (Set.mem_range_self i)) _
lemma ctrace (b : Fin m → Mat k n) (u : Fin m → k) (y : Mat k n) :
    Matrix.trace (comb b u * y) = ∑ i, u i * Matrix.trace (b i*y) := by
  simp only [comb,Finset.sum_mul,Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]

section recover
variable {tr : Γ → k} {a : Fin m → Γ} {q : Γ → Fin m → k}
variable {r : ℕ} {b : Fin r → Γ} {X : Fin r → Mat k n}
variable (eq : ∀ g h, row tr a (q g) h = tr (g*h))
variable (hx : Good X) (ht : traces tr b X) (s : Fin m → Fin r) (hs : b ∘ s = a)
include eq hx ht hs in
lemma short (w : List (Fin r)) (hw : w.length ≤ 2) :
    (w.map X).prod = comb (X ∘ s) (q (w.map b).prod) := by
  let d := (w.map X).prod - comb (X ∘ s) (q (w.map b).prod)
  let S := Algebra.adjoin k (Set.range X)
  have e : Algebra.adjoin k (Set.range (X ∘ s)) ≤ S :=
    Algebra.adjoin_mono (Set.range_comp_subset_range _ _)
  have mem : (w.map X).prod ∈ S := by
    apply S.list_prod_mem
    intro i hi
    exact Algebra.subset_adjoin (by
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hi
      exact Set.mem_range_self t)
  have dc : d ∈ S := S.sub_mem mem (e (cmem _ _))
  apply sub_eq_zero.mp
  apply hx _ dc
  intro y hy
  have H := spanWords X y hy
  clear hy
  change Matrix.trace (d*y)=0
  induction H using Submodule.span_induction with
  | zero => simp
  | add x y _ _ h g => rw [mul_add, Matrix.trace_add,h,g,add_zero]
  | smul c x _ h => rw [Matrix.mul_smul,Matrix.trace_smul,h,smul_zero]
  | mem z hz =>
    obtain ⟨v,hv,rfl⟩ := hz
    have e₁ := ht (w++v) (by simp;omega)
    simp only [List.map_append,List.prod_append] at e₁
    have e₂ (i) : Matrix.trace ((X ∘ s) i * (v.map X).prod) = tr (a i * (v.map b).prod) := by
      simpa only [Function.comp_apply,List.map_cons,List.prod_cons,←congrFun hs i]
        using ht ((s i)::v) (by simp;omega)
    unfold d
    rw [sub_mul,Matrix.trace_sub,e₁,ctrace]
    simp_rw [e₂]
    exact sub_eq_zero.mpr (eq _ _).symm

include eq hx ht hs in
lemma smallX (i : Fin r) : X i = comb (X ∘ s) (q (b i)) := by
  simpa using short eq hx ht s hs [i] (by simp)
include eq hx ht hs in
lemma smallP (i j : Fin r) : X i * X j = comb (X ∘ s) (q (b i*b j)) := by
  simpa using short eq hx ht s hs [i,j] (by simp)
include eq hx ht hs in
lemma smallG : Good (X ∘ s) := by
  have e : Algebra.adjoin k (Set.range X) = Algebra.adjoin k (Set.range (X ∘ s)) := by
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono (Set.range_comp_subset_range _ _))
    rintro _ ⟨i,rfl⟩
    rw [smallX eq hx ht s hs i]
    exact cmem _ _
  unfold Good at hx ⊢
  rwa [e] at hx

lemma trSub (t : Fin m → Fin r) (h : traces tr b X) : traces tr (b ∘ t) (X ∘ t) := by
  intro w hw
  simpa only [List.map_map] using h (w.map t) (by simpa)

include eq hx ht hs in
lemma compare {Y : Fin m → Mat k n} (g : U k n)
    (eg : ∀ i, X (s i) = cj g (Y i)) (z : Γ) :
    comb (X ∘ s) (q z) = cj g (comb Y (q z)) := by
  simp only [comb,Function.comp_apply,eg,cj,Finset.mul_sum,Finset.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul]
end recover

section glob
variable (P : Γ → H) (tr : Γ → k) (E : ∀ m : ℕ, (Fin m → Γ) → Fn L m → k)
def agrees (a : Fin m → Γ) (x : Tu L m) :=
  ∀ f, reg (pp (P ∘ a)) f → E m a f = f x
structure Packet : Prop where
  real : ∀ m, m ≤ n^2+2 → ∀ a : Fin m → Γ, ∃ x : Tu L m,
    Good (values x (pp (P ∘ a))) ∧ traces tr a (values x (pp (P ∘ a))) ∧ agrees P E a x
  sub : ∀ (m r), r ≤ n^2+2 → ∀ (a : Fin m → Γ), m ≤ n^2+2 →
    ∀ x, agrees P E a x → ∀ s : Fin r → Fin m, agrees P E (a ∘ s) (x ∘ s)

def align (Z : Γ → Mat k n) :=
  ∀ (r : ℕ), r ≤ 2 → ∀ u : Fin r → Γ, ∃ (x : Tu L r) (g : L),
    agrees P E u x ∧ traces tr u (values x (pp (P ∘ u))) ∧
    (∀ i, values x (pp (P ∘ u)) i = cj g.val (Z (u i))) ∧
    (∀ i j, values x (pp (P ∘ u)) i * values x (pp (P ∘ u)) j = cj g.val (Z (u i*u j)))

variable (pack : Packet P tr E)
include c pack in
set_option maxHeartbeats 1700000 in
lemma recover :
    ∃ m, ∃ a : Fin m → Γ, ∃ q : Γ → Fin m → k, ∃ Y : Fin m → Mat k n,
    Good Y ∧ nd tr a ∧ (∀ g u, row tr a (q g) u = tr (g*u)) ∧
    (∀ i, comb Y (q (a i)) = Y i) ∧ align P tr E (fun g => comb Y (q g)) := by
  obtain ⟨m,le,a,ha,q,hq⟩ := basis tr n fun r hr b => by
    obtain ⟨x,_,ht,_⟩ := pack.real r hr b
    exact ⟨_,ht⟩
  obtain ⟨y,hy,ht,he⟩ := pack.real m (by omega) a
  let Y := values y (pp (P ∘ a))
  refine ⟨m,a,q,Y,hy,ha,hq,?_,?_⟩
  · intro i
    exact (smallX hq hy ht id rfl i).symm
  intro r hr u
  let b := Fin.append a u
  let s : Fin m → Fin (m+r) := Fin.castAdd r
  let t := Fin.natAdd (m:=r) m
  have hs : b ∘ s = a := funext (Fin.append_left a u)
  have hu : b ∘ t = u := funext (Fin.append_right a u)
  obtain ⟨x,hx,hz,hh⟩ := pack.real (m+r) (by omega) b
  let X := values x (pp (P ∘ b))
  have as := pack.sub _ _ (show m ≤ n^2+2 by omega) b (by omega) x hh s
  rw [hs] at as
  have at' := pack.sub _ _ (show r ≤ n^2+2 by omega) b (by omega) x hh t
  rw [hu] at at'
  have es : X ∘ s = values (x ∘ s) (pp (P ∘ a)) := by rw [←hs];rfl
  have et : X ∘ t = values (x ∘ t) (pp (P ∘ u)) := by rw [←hu];rfl
  have gx : Good (X ∘ s) := smallG hq hx hz s hs
  rw [es] at gx
  obtain ⟨g,hg⟩ := same c (P ∘ a) hy gx fun f hf => (he f hf).symm.trans (as f hf)
  have cc : ∀ i, X (s i) = cj g.val (Y i) := fun i => (congrFun es i).trans (hg i)
  have zt : traces tr (b ∘ t) (X ∘ t) := trSub t hz
  rw [hu,et] at zt
  have hw (i) : b (t i) = u i := congrFun hu i
  refine ⟨x ∘ t,g,at',zt,?_,?_⟩
  · intro i
    rw [←et,Function.comp_apply,←hw]
    refine (smallX hq hx hz s hs (t i)).trans ?_
    exact compare hq hx hz s hs g cc _
  intro i j
  rw [←et,Function.comp_apply,Function.comp_apply,←hw,←hw]
  refine (smallP hq hx hz s hs (t i) (t j)).trans ?_
  exact compare hq hx hz s hs g cc _


end glob
section aux
variable {tr : Γ → k} {P : Γ → H} {E : ∀ m : ℕ, (Fin m → Γ) → Fn L m → k} {Z : Γ → Mat k n}
variable (h : align P tr E Z)
lemma catmul (g : U k n) (x y : Mat k n) : cj g x * cj g y = cj g (x*y) := by
  simp only [cj,mul_assoc]; rw [←mul_assoc g.inv, g.inv_val,one_mul]
include h in
lemma zmul (g u : Γ) : Z (g*u) = Z g * Z u := by
  obtain ⟨x,b,_,_,e,f⟩ := h 2 le_rfl ![g,u]
  have he := f 0 1
  rw [e,e,catmul] at he
  simpa [uncj] using congrArg (cj b.val⁻¹) he.symm
include h in
lemma traceZ (g : Γ) : Matrix.trace (Z g) = tr g := by
  obtain ⟨x,b,_,ht,e,_⟩ := h 1 (by decide) (fun _ => g)
  have he := ht [0] (by simp)
  simp only [List.map_singleton,List.prod_singleton,e,cj] at he
  rw [Matrix.trace_mul_comm,←mul_assoc,b.val.inv_val,one_mul] at he
  exact he
include c h in
lemma inCos (g : Γ) : ∃ y : L, y.val.val * (P g).val.val = Z g := by
  obtain ⟨x,b,_,_,e,_⟩ := h 1 (by decide) (fun _ => g)
  have hn : (P g).val ∈ Subgroup.normalizer (L : Set (U k n)) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer c.le).mp c.hn (P g).property
  have hb : (P g).val * b.val * (P g).val⁻¹ ∈ L := (hn b.val).mp b.property
  refine ⟨b⁻¹ * x 0 * ⟨_,hb⟩,?_⟩
  have ee : (b.val⁻¹ * (x 0).val * ((P g).val * b.val * (P g).val⁻¹)) * (P g).val =
      b.val⁻¹ * front x (pp (P ∘ fun _ => g)) 0 * b.val := by
    simp [front,pp,mul_assoc]
  refine (congrArg Units.val ee).trans ?_
  change cj b.val⁻¹ (values x (pp (P ∘ fun _ => g)) 0) = Z g
  rw [e,uncj]
include h in
lemma did (ρ : Γ → L) (hr : ∀ g, (ρ g).val.val * (P g).val.val = Z g)
    (r : ℕ) (le : r ≤ 2) (u : Fin r → Γ) : agrees P E u (ρ ∘ u) := by
  obtain ⟨x,b,he,_,e,_⟩ := h r le u
  intro f hf
  rw [he f hf]
  apply hf.2 b
  intro i
  apply Units.ext
  exact (e i).trans (congrArg (cj b.val) (hr (u i)).symm)
end aux


section
variable {tr : Γ → k} {a : Fin m → Γ} {q : Γ → Fin m → k}
lemma splits (Y : Fin m → Mat k n) (hy : Good Y)
    (f : Γ →* Mat k n) (eq : ∀ g, f g = comb Y (q g))
    (ea : ∀ i, f (a i) = Y i)
    (N : Subgroup Γ) (hn : N.Normal)
    (D : Submodule k (Fin n → k)) (hd : ∀ g ∈ N, invS (f g) D) :
    ∃ U, (∀ g ∈ N, invS (f g) U) ∧ IsCompl D U := by
  let T : Γ →* Module.End k (Fin n → k) := Matrix.toLinAlgEquiv'.toMonoidHom.comp f
  have hall : Exc1198.splitOn T ⊤ := by
    intro W _ hw
    obtain ⟨U,hu,hc⟩ := Crit1197.split Y hy W fun i => by rw [←ea]; exact hw (a i)
    refine ⟨U,?_,hc.disjoint,hc.sup_eq_top⟩
    intro g v hv
    change (f g).mulVec v ∈ U
    rw [eq,comb,Matrix.sum_mulVec]
    exact U.sum_mem fun i _ => by rw [Matrix.smul_mulVec]; exact U.smul_mem _ (hu i v hv)
  obtain ⟨U,hu,hv,hw⟩ := Exc1198.clifford T N hn (U:=⊤) (fun _ _ _ => Submodule.mem_top)
    hall D le_top (fun g => hd g.val g.property)
  exact ⟨U,fun g hg => hu ⟨g,hg⟩,hv,codisjoint_iff.mpr hw⟩

lemma viaTrace (ha : nd tr a) (hq : ∀ g u, row tr a (q g) u = tr (g*u))
    (Y : Fin m → Mat k n) :
    ∃ R : Fin m → Mat k n, ∀ g, comb Y (q g) = comb R (fun i => tr (g*a i)) := by
  let F : (Fin m → k) →ₗ[k] (Fin m → k) :=
    { toFun := fun u i => row tr a u (a i)
      map_add' := fun u v => by ext; simp [row,add_mul,Finset.sum_add_distrib]
      map_smul' := fun r u => by ext; simp [row,mul_assoc,Finset.mul_sum] }
  have hi : Function.Injective F :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun u h => ha u (fun j => congrFun h j))
  let e := LinearEquiv.ofBijective F ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  let C : (Fin m → k) →ₗ[k] Mat k n :=
    { toFun := comb Y
      map_add' := fun u v => by simp [comb,add_smul,Finset.sum_add_distrib]
      map_smul' := fun r u => by simp [comb,Finset.smul_sum,mul_smul] }
  let T := C.comp e.symm.toLinearMap
  let b := Pi.basisFun k (Fin m)
  refine ⟨fun i => T (b i),fun g => ?_⟩
  have ee : e (q g) = fun i => tr (g*a i) := funext fun i => hq _ _
  have u := congrArg T (b.sum_repr (e (q g)))
  rw [map_sum] at u
  simp only [map_smul, b, Pi.basisFun_repr] at u
  rw [←ee]
  refine Eq.trans ?_ u.symm
  change C (q g) = C (e.symm (e (q g)))
  rw [e.symm_apply_apply]
end


section
variable {K : Type} [Field K] [Algebra K k] [Algebra.IsAlgebraic K k]
  [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace k] [IsTopologicalRing k]
  {W : Subgroup Γ} {V : Set Γ} {B : Subalgebra K k} {tr : Γ → k}
lemma regular (d : Γ →* Equiv.Perm (Fin n)) (op : IsOpen (d.ker : Set Γ))
    (uv : V ⊆ W) (fd : FiniteDimensional K B)
    (ht : ∀ g ∈ W, tr g ∈ B) (hc : ∀ a ∈ W, ContinuousOn (fun x => tr (x*a)) V)
    (a : Fin m → W) (R : Fin m → Mat k n) (b : Γ → Mat k n)
    (eq : ∀ x ∈ W, b x * (TJ.perm k d x).val = comb R (fun i => tr (x*(a i).val))) :
    ∃ D : Subalgebra K k, FiniteDimensional K D ∧ nice K V W D b := by
  let v := fun p : Fin m × I2 n => R p.1 p.2.1 p.2.2
  let D := B ⊔ Algebra.adjoin K (Set.range v)
  have fd' : Module.Finite K (Algebra.adjoin K (Set.range v)) :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range v)
      (fun x _ => (Algebra.IsAlgebraic.isIntegral (K:=K) (A:=k)).isIntegral x)
  have cf (i : Fin m) (r s : Fin n) : R i r s ∈ D :=
    (le_sup_right : Algebra.adjoin K (Set.range v) ≤ D) (Algebra.subset_adjoin ⟨(i,r,s),rfl⟩)
  let Q := fun x => comb R (fun i => tr (x*(a i).val))
  have hQ : nice K V W D Q := by
    constructor
    · intro i j
      simp only [Q,comb,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      exact continuousOn_finsetSum _ fun z _ => (hc _ (a z).property).mul continuousOn_const
    · intro x hx i j
      simp only [Q,comb,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      exact D.sum_mem fun z _ => D.mul_mem
        ((le_sup_left : B ≤ D) (ht _ (W.mul_mem hx (a z).property))) (cf _ _ _)
  have h := hQ.mul (niceP d op).2
  have ex (x : Γ) (hx : x ∈ W) : b x = Q x * (TJ.perm k d x).inv := by
    rw [show Q x = _ from (eq x hx).symm,mul_assoc,Units.val_inv,mul_one]
  refine ⟨D,Subalgebra.finite_sup _ _,fun i j => (h.1 i j).congr fun x hx => ?_,fun x hx i j => ?_⟩
  · exact congrArg (fun y => y i j) (ex x (uv hx))
  · rw [ex x hx];exact h.2 x hx i j
end


section trf
variable {A B : Fin m → Mat k n}
lemma reprAll (L : Subgroup (Mat k n)ˣ) (A B : Fin m → Mat k n)
    (x : Mat k n) (h : x ∈ Algebra.adjoin k (Set.range A)) : ∃ y, Rep L A B x y := by
  induction h using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨B i,ExcMinimal.Z k n i,ExcMinimal.evZ B i,fun g => ExcMinimal.evZ _ _⟩
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    have h (D : Fin m → Mat k n) : evMat D ((C r : VR k n m) • (1 : Mat (VR k n m) n)) = r • (1 : Mat k n) := by
      rw [show (1 : Mat k n) = evMat D 1 from (map_one _).symm]
      ext i j
      by_cases e : i = j <;> simp [evMat,RingHom.mapMatrix_apply,Matrix.one_apply,e]
    exact ⟨_,_,h B,fun g => by rw [h];simp [cj,Matrix.mul_smul,Matrix.smul_mul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,T,ht,ha⟩ := hx
    obtain ⟨v,S,hs,hb⟩ := hy
    exact ⟨u+v,T+S,by rw [map_add,ht,hs],fun g => by rw [map_add,ha,hb];simp [cj,mul_add,add_mul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨_,hu.mul hv⟩

lemma repNil {x y : Mat k n} (hb : cl L A B)
    (h : Rep L A B x y) (hu : IsNilpotent (x-1)) : IsNilpotent (y-1) := by
  have t : Rep L A B (x-1) (y-1) := by
    obtain ⟨T,ht,ha⟩ := h
    refine ⟨T-1,by rw [map_sub,ht,map_one],fun g => ?_⟩
    rw [map_sub,ha,map_one]
    simp [cj,mul_sub,sub_mul]
  have f (i : ℕ) : Rep L A B ((x-1)^i) ((y-1)^i) := by
    induction i with
    | zero => rw [pow_zero,pow_zero]; exact Rep.one L A B
    | succ i ih => rw [pow_succ,pow_succ]; exact ih.mul t
  obtain ⟨i,hi⟩ := hu
  have z := f i
  rw [hi] at z
  exact ⟨i,z.uniq hb ⟨0,map_zero _,fun g => by simp [cj]⟩⟩

include c in
lemma jmove (hb : cl L A B) (x : H) (hx : x.val.val ∈ Algebra.adjoin k (Set.range A))
    (y : U k n) (rxy : Rep L A B x.val.val y.val) (hy : Module.End.IsSemisimple y.val.toLin') :
    Has L x.val.val y.val := by
  obtain ⟨s,u,hc,xe,hs,hu,hv⟩ :=
    Conjectures.LanglandsBridges.BridgeCyclicJordanEnvelope k n x.val
  let S := Algebra.adjoin k (Set.range A)
  have cv (z : (Mat k n)ˣ) (a b : ℤ) (ze : z = s^a * u^b) :
      ∀ f : TwW.R k n, (∀ r : ℕ, eval (ent (x.val^r).val) f = 0) → eval (ent z.val) f = 0 := by
    intro f hr
    rw [ze]
    let j : I2 n → Bool × I2 n := fun t => (true,t)
    dsimp only at hv
    have t := hv (rename j f) (fun r => by rw [eval_rename];exact hr r) a b
    rw [eval_rename] at t
    exact t
  have se := cv s 1 0 (by simp)
  have ue := cv u 0 1 (by simp)
  have sH := c.he s fun f hf => se f fun r => hf (x^r)
  have uH := c.he u fun f hf => ue f fun r => hf (x^r)
  have sS : s.val ∈ S := subclosed S.toSubmodule fun f hf =>
    se f fun r => hf _ (by rw [Units.val_pow_eq_pow_val];exact S.pow_mem hx r)
  have uS : u.val ∈ S := subclosed S.toSubmodule fun f hf =>
    ue f fun r => hf _ (by rw [Units.val_pow_eq_pow_val];exact S.pow_mem hx r)
  have uL := unip_mem c.lc c.hn c.fi ⟨u,uH⟩ hu
  have pa : TwW.Part L x.val.val s := ⟨hs,⟨u,uL⟩,hu,hc,congrArg Units.val xe⟩
  obtain ⟨z,hz⟩ := reprAll L A B _ sS
  obtain ⟨a,ha⟩ := hz.conj hb c.lc c.he c.hr c.le c.hn c.fi ⟨s,sH⟩ hs
  let t := a.val * s * a.val⁻¹
  change t.val = z at ha
  rw [←ha] at hz
  obtain ⟨w,hw⟩ := reprAll L A B _ uS
  obtain ⟨v,rfl⟩ := hw.unit hb
  have vc : Commute t v := by
    apply Units.ext
    have q := hz.mul hw
    rw [hc.units_val.eq] at q
    exact q.uniq hb (hw.mul hz)
  have eq : t*v = y*1 := by
    rw [mul_one]
    apply Units.ext
    rw [xe,Units.val_mul] at rxy
    exact (hz.mul hw).uniq hb rxy
  have hty := (FDJordan.unique vc (semConj s a.val hs) (repNil hb hw hu)
    (Commute.one_right y) hy (by simp) eq).1
  apply (partHas pa (fun _ => hy)).mpr
  refine ⟨a⁻¹,?_⟩
  rw [←hty,Subgroup.coe_inv]
  exact (uncj a.val s.val).symm
end trf


include c in
lemma good1 (u : H) (hs : Module.End.IsSemisimple u.val.val.toLin') :
    Good (fun _ : Fin 1 => u.val.val) := by
  apply (Crit1197.all AscGlue.ascent ODesc.descent k n 1 H c.he c.hr
    (fun _ => u) L c.le c.hn c.fi c.lc).2.mp
  intro D hd
  have sp (W : Submodule k (Fin n → k)) (hw : ∀ _ : Fin 1, ∀ x ∈ W, u.val.val.mulVec x ∈ W) :
      ∃ U : Submodule k (Fin n → k), (∀ _ : Fin 1, ∀ x ∈ U, u.val.val.mulVec x ∈ U) ∧ IsCompl W U := by
    obtain ⟨U,hu,hu'⟩ := Module.End.isSemisimple_iff.mp hs W
      ((Module.End.mem_invtSubmodule _).mpr fun x hx => hw 0 x hx)
    exact ⟨U,fun _ _ hx => (Module.End.mem_invtSubmodule _).mp hu hx,hu'⟩
  obtain ⟨g,hg⟩ := SemTrace.closed_of_split k n 1 (fun _ => u.val.val) sp D
    (fun p hp => hd p fun x => hp x.val)
  exact ⟨⟨g,Subgroup.mem_top _⟩,hg⟩
include c in
lemma localJ (P : H) (x t : L) (hs : Module.End.IsSemisimple (t.val.val*P.val.val).toLin')
    (he : ∀ f : Fn L 1, reg (fun _ => P.val) f → f (fun _ => x) = f (fun _ => t)) :
    Has L (x.val.val*P.val.val) (t.val.val*P.val.val) := by
  let p := fun _ : Fin 1 => P
  let X := fun _ : Fin 1 => x
  let T := fun _ : Fin 1 => t
  obtain ⟨y,hy,hb⟩ := closept c p X
  have gt : Good (values T (pp p)) := good1 c (shift c p T 0) hs
  obtain ⟨a,ha⟩ := same c p gt hy fun f hf => (he f hf).symm.trans (regEq c p hb f hf).symm
  have ax : front y (pp p) 0 = a.val * (t.val * P.val) * a.val⁻¹ := Units.ext (ha 0)
  have ss : Module.End.IsSemisimple (front y (pp p) 0).val.toLin' := by
    rw [ax];exact semConj _ _ hs
  have ep : Rep L (values X (pp p)) (values y (pp p))
      (values X (pp p) 0) (values y (pp p) 0) :=
    ⟨ExcMinimal.Z k n 0,ExcMinimal.evZ _ _,fun _ => ExcMinimal.evZ _ _⟩
  obtain ⟨u,v,hv,hc,hx⟩ := jmove c hb (shift c p X 0)
    (Algebra.subset_adjoin ⟨0,rfl⟩) (front y (pp p) 0) ep ss
  refine ⟨u*a,v,hv,?_⟩
  rw [Subgroup.coe_mul,cjc,show cj a.val (t.val.val*P.val.val) = (front y (pp p) 0).val from (ha 0).symm]
  exact ⟨hc,hx⟩


lemma coordWord (w : List (Fin m)) (i j : Fin n) :
    ∃ q : MvPolynomial (Id n m) k, ∀ z : Fin m → U k n,
    eval (coor z) q = (w.map (fun u => (z u).val)).prod i j := by
  induction w generalizing i j with
  | nil => exact ⟨C ((1 : Mat k n) i j),by simp⟩
  | cons a w ih =>
    choose r hr using ih
    refine ⟨∑ t, X (a,true,i,t)*r t j,fun z => ?_⟩
    rw [map_sum,List.map_cons,List.prod_cons,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun t _ => by rw [map_mul,eval_X,hr];rfl
lemma wordreg (L : Subgroup (Mat k n)ˣ) (P : Fin m → U k n) (w : List (Fin m)) :
    reg P (fun x : Tu L m => Matrix.trace (w.map (values x P)).prod) := by
  choose r hr using coordWord (k:=k) w (n:=n)
  obtain ⟨q,hq⟩ := polyShift (L:=L) P (∑ i, r i i)
  refine ⟨⟨q,fun x => ?_⟩,?_⟩
  · dsimp only; rw [←hq,map_sum,Matrix.trace]
    exact Finset.sum_congr rfl fun i _ => (hr i i _).symm
  intro a x y h; clear hq q hr r; dsimp only
  have he : (w.map (values y P)).prod = cj a.val (w.map (values x P)).prod := by
    induction w with
    | nil => simp [cj]
    | cons i w ih =>
      simp only [List.map_cons,List.prod_cons,ih,←catmul]
      rw [show values y P i = cj a.val (values x P i) from congrArg Units.val (h i)]
  rw [he,cj,Matrix.trace_mul_comm,←mul_assoc,a.val.inv_val,one_mul]

lemma changeAct (P : Fin m → U k n) (f : Fn L m) :
    reg P f ↔ ((∃ q, ∀ x, f x = func q x) ∧ ∀ (a : L) (x y : Tu L m),
      (∀ i, (y i).val.val = a.val.val * (x i).val.val * cj (P i) a.val.inv) → f y = f x) := by
  refine and_congr_right fun _ => ⟨fun h a x y t => h a x y ?_,fun h a x y t => h a x y ?_⟩
  · intro i
    apply Units.ext
    have e := (rmP (P i) _ _ _).mp (t i)
    rw [mul_assoc a.val.val (x i).val.val] at e
    exact e
  · intro i
    rw [rmP,mul_assoc a.val.val (x i).val.val]
    exact congrArg Units.val (t i)


end
end ByW
open ByW

set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4BoundedExcursionWeilReconstruction : (by
  classical
  exact
    ∀ (Γ P : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      (l n r : ℕ) [Fact l.Prime] (k : Type)
      [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k],
    let I := Fin n
    let J := Fin r
    let M := Matrix I I k
    let Z := Bool × I × I
    let coord := fun (a : Mˣ) (i : Z) =>
      if i.1 then a.val i.2.1 i.2.2 else a.inv i.2.1 i.2.2
    ∀ (L : Subgroup Mˣ) (τ : Γ →* Equiv.Perm I) (W : Subgroup Γ)
      (geom : Set Γ) (inertia fr : P → Set Γ)
      (u : I → J → ℤ) (z : P → J → kˣ) (t : P → L)
      (tr : Γ → k) (B : Subalgebra (Padic l) k),
    let van := fun f : MvPolynomial Z k =>
      ∀ x : L, MvPolynomial.eval (coord x.val) f = 0
    let act := fun (g : Γ) (a : M) =>
      Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
    let perm := fun g : Γ => (Matrix.of fun i j => if i = τ g j then 1 else 0 : M)
    let X := fun m : ℕ => Fin m → L
    let reg := fun (m : ℕ) (y : Fin m → Γ) (f : X m → k) =>
      (∃ p : MvPolynomial (Fin m × Z) k, ∀ x : X m,
        f x = MvPolynomial.eval (fun a => coord (x a.1).val a.2) p) ∧
      ∀ (a : L) (x b : X m),
        (∀ i, (b i).val.val = a.val.val * (x i).val.val * act (y i) a.val.inv) → f b = f x
    let small := fun (m : ℕ) (y : Fin m → Γ) => m ≤ n^2 + 2 ∧ ∀ i, y i ∈ W
    0 < n →
    (∀ f h, van (f*h) → van f ∨ van h) →
    (∀ x : Mˣ, (∀ f, van f → MvPolynomial.eval (coord x) f = 0) → x ∈ L) →
    (∀ N : Subgroup L, N.Normal → (∀ a ∈ N, (a.val.val - 1)^n = 0) → N = ⊥) →
    (∀ g : Γ, ∀ x : L, ∃ y : L, y.val.val = act g x.val.val) →
    IsOpen (τ.ker : Set Γ) → geom ⊆ (W : Set Γ) →
    (∀ v, fr v ⊆ (W : Set Γ) ∧ inertia v ⊆ (W : Set Γ) ∧ inertia v ⊆ (τ.ker : Set Γ)) →
    (∀ v, (t v).val.val = Matrix.diagonal fun i => (∏ j, z v j ^ u i j).val) →
    FiniteDimensional (Padic l) B → (∀ g ∈ W, tr g ∈ B) →
    (∀ a ∈ W, ContinuousOn (fun x => tr (x*a)) geom) →
    (∀ v, ∀ g ∈ inertia v, ∀ a ∈ W, tr (g*a) = tr a) →
    ∀ E : ∀ m : ℕ, (Fin m → Γ) → (X m → k) → k,
    (∀ m y, small m y → ∀ c : k, E m y (fun _ => c) = c) →
    (∀ m y, small m y → ∀ f h, reg m y f → reg m y h →
      E m y (f+h) = E m y f + E m y h ∧ E m y (f*h) = E m y f * E m y h) →
    (∀ m y, small m y → ∀ d : ℕ, d ≤ n^2 + 2 →
      ∀ (s : Fin d → Fin m) (f : X d → k), reg d (y ∘ s) f →
        E m y (fun x => f (x ∘ s)) = E d (y ∘ s) f) →
    (∀ m y, small m y → ∀ w : List (Fin m), w.length ≤ n^2 + 2 →
      E m y (fun x => Matrix.trace ((w.map (fun i => (x i).val.val * perm (y i))).prod)) =
        tr ((w.map y).prod)) →
    (∀ v, ∀ g ∈ fr v, ∀ f, reg 1 (fun _ => g) f →
      E 1 (fun _ => g) f = f (fun _ => t v)) →
    ∃ ρ : Γ → L,
      (∀ g ∈ W, ∀ a ∈ W, (ρ (g*a)).val.val = (ρ g).val.val * act g (ρ a).val.val) ∧
      (∀ i j, ContinuousOn (fun g => (ρ g).val.val i j) geom) ∧
      (∃ A : Subalgebra (Padic l) k, FiniteDimensional (Padic l) A ∧
        ∀ g ∈ W, ∀ i j, (ρ g).val.val i j ∈ A) ∧
      (∀ g ∈ W, Matrix.trace ((ρ g).val.val * perm g) = tr g) ∧
      (∀ m y, small m y → m ≤ 2 → ∀ f, reg m y f → E m y f = f (ρ ∘ y)) ∧
      (∀ v, ∀ g ∈ inertia v, ρ g = 1) ∧
      (∀ v, ∀ g ∈ fr v, ∃ a b : L,
        let s := a.val.val * (t v).val.val * act g a.val.inv
        (b.val.val - 1)^n = 0 ∧ b.val.val * s = s * act g b.val.val ∧
          (ρ g).val.val = b.val.val * s) ∧
      let stable := fun Y : Submodule k (I → k) =>
        ∀ g ∈ W, τ g = 1 → ∀ x ∈ Y, (ρ g).val.val.mulVec x ∈ Y
      ∀ Y, stable Y → ∃ Y', stable Y' ∧ IsCompl Y Y') := by
  classical
  intro Γ Places _ _ _ l n r _ k _ _ _ _ I J M Z coord L d W geom inertia fr u z t tr B van act perm X reg small
  intro hn _ lc rl ha op uw wt tz fd bt ct inert E cons alg sub word ev
  haveI : CharZero k := ⟨fun a b hab => Nat.cast_injective (R:=Padic l) ((algebraMap (Padic l) k).injective (by simpa using hab))⟩
  let P := TJ.perm k d
  have ac (g : Γ) (x : M) : act g x = cj (P g) x := (TJ.permAct d g x).symm
  have pe (g : Γ) : perm g = (P g).val := (TJ.perm_eq k d g).symm
  have lc' : Closed L := closedL fun x hx => lc x fun f hf => hx f fun a h => hf ⟨a,h⟩
  have lr : Red L := fun N h z => rl N h fun v hv => TJ.nilpow (z ⟨v,hv⟩)
  let H := P.range ⊔ L
  have nc : P.range ≤ Subgroup.normalizer (L : Set Mˣ) := by
    apply perNormal d
    intro g x hx
    obtain ⟨y,hy⟩ := ha g ⟨x,hx⟩
    exact ⟨y.val,y.property,hy.trans (ac _ _)⟩
  haveI : Finite P.range := perFin d
  have le : L ≤ H := le_sup_right
  have no : (L.subgroupOf H).Normal := Subgroup.normal_subgroupOf_sup_of_le_normalizer nc
  have fi' : (L.subgroupOf H).FiniteIndex := fi nc
  have c : Context H L := ⟨lc',closedH nc lc',redH lc' le no fi' lr,le,no,fi'⟩
  let Q : W → H := fun g => ⟨P g.val,(le_sup_left : P.range ≤ H) ⟨g.val,rfl⟩⟩
  have rg (m : ℕ) (a : Fin m → Γ) (f : Exc1198.Fn L m) :
      ByW.reg (P ∘ a) f ↔ reg m a f := by
    rw [changeAct]
    simp only [reg,ac]
    rfl
  let T := fun g : W => tr g.val
  let E₀ := fun m (a : Fin m → W) => E m (W.subtype ∘ a)
  have sm (m : ℕ) (h : m ≤ n^2+2) (a : Fin m → W) : small m (W.subtype ∘ a) :=
    ⟨h,fun i => (a i).property⟩
  have pack : Packet Q T E₀ := by
    constructor
    · intro m h a
      have hs := sm m h a
      have eh : AlgC (pp (Q ∘ a)) (E₀ m a) :=
        ⟨cons _ _ hs,fun f b hf hb => alg _ _ hs f b
          ((rg m (W.subtype ∘ a) f).mp hf) ((rg m (W.subtype ∘ a) b).mp hb)⟩
      obtain ⟨x,hx,he⟩ := ByW.real c (Q ∘ a) _ eh
      refine ⟨x,hx,?_,he⟩
      intro w hw
      refine (he _ (wordreg L _ w)).symm.trans ?_
      have w' := word _ _ hs w hw
      simp only [pe] at w'
      change _ = tr (W.subtype (w.map a).prod)
      rw [map_list_prod,List.map_map]
      exact w'
    intro m d hd a h x hx s f hf
    have h1 : reg d ((W.subtype ∘ a) ∘ s) f := (rg _ _ f).mp hf
    refine (sub _ _ (sm m h a) _ hd s f h1).symm.trans (hx _ ?_)
    obtain ⟨⟨p,hp⟩,hi⟩ := hf
    refine ⟨⟨rename (fun i => (s i.1,i.2)) p,fun y => ?_⟩,?_⟩
    · rw [func,eval_rename]
      exact hp _
    · intro b y z hy
      exact hi b (y ∘ s) (z ∘ s) fun i => hy (s i)
  obtain ⟨m,a,q,Y,hy,hq,he,ea,h⟩ := recover c Q T E₀ pack
  let F := fun g : W => comb Y (q g)
  choose ψ hp using inCos c h
  let ρ := fun g : Γ => if hg : g ∈ W then ψ ⟨g,hg⟩ else (1 : L)
  have eψ (g : W) : ρ g.val = ψ g := dif_pos g.property
  have eρ (g : Γ) (hg : g ∈ W) : (ρ g).val.val * (P g).val = F ⟨g,hg⟩ := by
    rw [eψ ⟨g,hg⟩]
    exact hp _
  have mF (g u : W) : F (g*u) = F g * F u := zmul h g u
  have h1 : F 1 = 1 := by
    have un : IsUnit (F 1) := ⟨(ψ 1).val*(Q 1).val,hp 1⟩
    apply un.mul_right_cancel
    rw [one_mul,←mF,mul_one]
  let f : W →* M := { toFun := F, map_one' := h1, map_mul' := mF }
  obtain ⟨R,hR⟩ := viaTrace hq he Y
  obtain ⟨D,df,dg,dh⟩ := regular d op uw fd bt ct a R (fun g => (ρ g).val.val)
    (fun g hg => (eρ g hg).trans (hR _))
  have de (g : W) (hd : d g.val = 1) : (ρ g.val).val.val = f g := by
    have e := eρ g.val g.property
    rw [show P g.val = 1 from perOne d _ hd,Units.val_one,mul_one] at e
    exact e
  have test (m : ℕ) (y : Fin m → Γ) (sm : small m y) (hm : m ≤ 2)
      (b : X m → k) (hb : reg m y b) : E m y b = b (ρ ∘ y) := by
    let v : Fin m → W := fun i => ⟨y i,sm.2 i⟩
    have eq : ρ ∘ y = ψ ∘ v := funext fun i => eψ (v i)
    rw [eq]
    exact did h ψ hp m hm v b ((rg _ _ _).mpr hb)
  refine ⟨ρ,?_,dg,⟨D,df,dh⟩,?_,?_,?_,?_,?_⟩
  · intro g hg v hv
    rw [ac,coc,eρ _ (W.mul_mem hg hv),eρ g hg,eρ v hv]
    exact mF ⟨g,hg⟩ ⟨v,hv⟩
  · intro g hg
    rw [pe,eρ g hg]; exact traceZ h ⟨g,hg⟩
  · exact test
  · intro v g hg
    let w : W := ⟨g,(wt v).2.1 hg⟩
    have ef : f w = f 1 :=
      (hR w).trans <| Eq.trans (congrArg (comb R) (show (fun i => T (w*a i)) = fun i => T (1*a i) by
        funext i
        rw [one_mul]
        exact inert v g hg _ (a i).property)) (hR 1).symm
    apply Subtype.ext
    apply Units.ext
    exact (de w ((wt v).2.2 hg)).trans (ef.trans (map_one f))
  · intro v g hg
    let w : W := ⟨g,(wt v).1 hg⟩
    have ss : Module.End.IsSemisimple ((t v).val.val*(P g).val).toLin' := by
      rw [←pe]
      apply (TJ.properties k Γ n d g (t v).val).1.mp
      rw [tz]
      exact diagonal d g _
    simp only [ac]
    apply (twistHas L (P g) _ _).mpr
    refine localJ c (Q w) (ρ g) (t v) ss ?_
    intro b hb
    have eb := (rg 1 (fun _ => g) b).mp hb
    exact (test 1 (fun _ => g) ⟨by omega,fun _ => w.property⟩ (by decide) b eb).symm.trans (ev v g hg b eb)
  · intro stable Z hz
    let N := (d.comp W.subtype).ker
    obtain ⟨U,hu,huc⟩ := splits Y hy f (q:=q) (fun _ => rfl) (a:=a) ea N (by infer_instance) Z
      (fun g h => by rw [←de g h];exact hz _ g.property h)
    refine ⟨U,fun g hg he' => ?_,huc⟩
    rw [de (⟨g,hg⟩ : W) he']
    exact hu ⟨g,hg⟩ he'
