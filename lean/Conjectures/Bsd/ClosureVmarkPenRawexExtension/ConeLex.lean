import Mathlib
import Conjectures.Bsd.ClosureVmarkPenRawexExtension.Descent

/- Adapted from OpenAI math, BSD/RADCOM/Pencil, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Pencil exactness on cones and equalizers for the verified tower and sheet definitions. -/
noncomputable section

open Conjectures.Bsd.SeedEcTower hiding KB
open Conjectures.Bsd.SeedC03 (Sheet KB)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.TowerUnified
open Conjectures.Bsd.RadcomMegaC07C08.PenExt

namespace Conjectures.Bsd.TowerUnified.Pen.Proof

open HMat

variable {T : Tower} {C : Sheet} {F : Pen T C}
  {D : Set (HMat ℕ)} {X : C.Ob} {u v d : HMat ℕ}
  {s t a b a' b' : T.A} {x y z : Legs T C}

/-- Lex pencil rule on cones. -/
structure Koszul (F : Pen T C) (D : Set (HMat ℕ))
    (u d : HMat ℕ) (s t : T.A) : Prop extends T.Pencil d s t where
  cancel {X : C.Ob} {x y : Legs T C} :
    Cone F D X u x → Cone F D X u y →
    EqCone D (u+d) (move x s) (move y s) →
    EqCone D (u+d) (move x t) (move y t) →
    EqCone D u x y
  lift {X : C.Ob} {x y : Legs T C} :
    Cone F D X (u+d) x → Cone F D X (u+d) y →
    EqCone D (u+d+d) (move x t) (move y s) →
    ∃ z, Cone F D X u z ∧ EqCone D (u+d) (move z s) x ∧ EqCone D (u+d) (move z t) y

theorem Cone.zero_apply (hx : Cone F D X u x) (hv : v ∈ D) (e : C.El) :
    x v 0 e = 0 := by
  have h0 := Submodule.zero_mem (T.H (v-u))
  have ha := hx.add hv h0 h0
  rw [add_zero] at ha
  have h := Arr.congr_apply ha e
  rw [Arr.add_apply ((hx.on hv h0).par (hx.on hv h0))] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

variable [T.Laws]

/-- Two decompositions differ by a Koszul relation. -/
theorem change_split (p : T.Pencil d s t)
    (ha : a ∈ T.H (v-(u+d))) (hb : b ∈ T.H (v-(u+d)))
    (ha' : a' ∈ T.H (v-(u+d))) (hb' : b' ∈ T.H (v-(u+d)))
    (e : a*s+b*t = a'*s+b'*t) :
    ∃ k ∈ T.H (v-(u+d+d)), a = a'+k*t ∧ b' = k*s+b := by
  have eq : s*(a-a') = t*(b'-b) := by
    rw [mul_comm s, mul_comm t, sub_mul, sub_mul, sub_eq_sub_iff_add_eq_add]
    rwa [add_comm (b'*t)]
  obtain ⟨k,hk,r₁,r₂⟩ := T.pencil_kernel p
    (Submodule.sub_mem _ hb' hb) (Submodule.sub_mem _ ha ha') eq
  rw [← sub_sub]
  rw [mul_comm t] at r₂
  rw [mul_comm s] at r₁
  exact ⟨k,hk,sub_eq_iff_eq_add'.mp r₂,sub_eq_iff_eq_add.mp r₁⟩

theorem eval_split (p : T.Pencil d s t)
    (hx : Cone F D X (u+d) x) (hy : Cone F D X (u+d) y)
    (he : EqCone D (u+d+d) (move x t) (move y s))
    (hv : v ∈ D)
    (ha : a ∈ T.H (v-(u+d))) (hb : b ∈ T.H (v-(u+d)))
    (ha' : a' ∈ T.H (v-(u+d))) (hb' : b' ∈ T.H (v-(u+d)))
    (e : a*s+b*t = a'*s+b'*t) :
    x v a + y v b = x v a' + y v b' := by
  obtain ⟨k,hk,rfl,rfl⟩ := change_split p ha hb ha' hb' e
  have eq : x v (k*t) = y v (k*s) := he.eq hv hk
  have hkt := T.comp_mem hk (p.right_at (u+d))
  have hks := T.comp_mem hk (p.left_at (u+d))
  rw [hx.add hv ha' hkt, hy.add hv hks hb, eq]
  have ha₁ := hx.on hv ha'
  have hb₁ := hy.on hv hks
  have hc₁ := hy.on hv hb
  refine Arr.ext rfl rfl (fun z => ?_)
  rw [Arr.add_apply (f := x v a' + y v (k*s)) (g := y v b) ⟨(ha₁.par hc₁).1, (ha₁.par hc₁).2⟩,
    Arr.add_apply (f := x v a') (g := y v (k*s) + y v b) ⟨(ha₁.par hb₁).1, (ha₁.par hb₁).2⟩,
    Arr.add_apply (ha₁.par hb₁), Arr.add_apply (hb₁.par hc₁), add_assoc]

/-- If the whole domain is high enough, prove pencil rule directly. -/
theorem koszul_high (p : T.Pencil d s t) (hs : d.Step)
    (high : ∀ v ∈ D, u+d+d+d ≤ v) :
    Koszul F D u d s t where
  toPencil := p
  cancel {X x y} hx hy es et := by
    refine ⟨?_⟩
    intro v f hv hf
    obtain ⟨a,ha,b,hb,rfl⟩ := high_lift p hs (high v hv) hf
    have ha' := T.comp_mem ha (p.left_at u)
    have hb' := T.comp_mem hb (p.right_at u)
    rw [hx.add hv ha' hb', hy.add hv ha' hb']
    exact congrArg₂ (· + ·) (es.eq hv ha) (et.eq hv hb)
  lift {X x y} hx hy he := by
    have ex : ∀ v ∈ D, ∀ f ∈ T.H (v-u),
        ∃ c, (Arr.On c X (F.obj v)) ∧
        ∀ a ∈ T.H (v-(u+d)), ∀ b ∈ T.H (v-(u+d)), f = a*s+b*t → c = x v a + y v b := by
      intro v hv f hf
      obtain ⟨a,ha,b,hb,rfl⟩ := high_lift p hs (high v hv) hf
      exact ⟨x v a + y v b,⟨(hx.on hv ha).src,(hx.on hv ha).tgt⟩,fun _ ha' _ hb' =>
        eval_split p hx hy he hv ha hb ha' hb'⟩
    let : Nonempty C.Arr := ⟨X.id⟩
    choose! z hz hz' using ex
    refine ⟨z,⟨fun hv hf => hz _ hv _ hf, ?_, ?_⟩, ⟨?_⟩, ⟨?_⟩⟩
    · intro v f g hv hf hg
      obtain ⟨a,ha,b,hb,rfl⟩ := high_lift p hs (high v hv) hf
      obtain ⟨a',ha',b',hb',rfl⟩ := high_lift p hs (high v hv) hg
      rw [hz' _ hv _ hf _ ha _ hb rfl, hz' _ hv _ hg _ ha' _ hb' rfl,
        hz' _ hv _ (Submodule.add_mem _ hf hg)
          _ (Submodule.add_mem _ ha ha') _ (Submodule.add_mem _ hb hb')
          (by rw [add_mul, add_mul, add_add_add_comm]),
        hx.add hv ha ha', hy.add hv hb hb']
      have h₁ := hx.on hv ha
      have h₂ := hx.on hv ha'
      have h₃ := hy.on hv hb
      have h₄ := hy.on hv hb'
      refine Arr.ext rfl rfl (fun e => ?_)
      rw [Arr.add_apply (f := x v a + x v a') (g := y v b + y v b') ⟨(h₁.par h₃).1, (h₁.par h₃).2⟩,
        Arr.add_apply (f := x v a + y v b) (g := x v a' + y v b') ⟨(h₁.par h₂).1, (h₁.par h₂).2⟩,
        Arr.add_apply (h₁.par h₂), Arr.add_apply (h₃.par h₄),
        Arr.add_apply (h₁.par h₃), Arr.add_apply (h₂.par h₄), add_add_add_comm]
    · intro v w f g hv hw hf hg
      obtain ⟨a,ha,b,hb,rfl⟩ := high_lift p hs (high v hv) hf
      rw [hz' _ hv _ hf _ ha _ hb rfl, Arr.comp_add _ ((hx.on hv ha).par (hy.on hv hb)),
        hx.comp hv hw ha hg, hy.comp hv hw hb hg,
        hz' _ hw _ (T.comp_mem hg hf) _ (T.comp_mem hg ha) _ (T.comp_mem hg hb)
          (by rw [mul_add, mul_assoc, mul_assoc])]
    · intro v a hv ha
      have h0 := Submodule.zero_mem (T.H (v-(u+d)))
      rw [move, hz' _ hv _ (T.comp_mem ha (p.left_at u)) _ ha _ h0 (by simp)]
      refine Arr.ext rfl rfl (fun e => ?_)
      rw [Arr.add_apply ((hx.on hv ha).par (hy.on hv h0)), hy.zero_apply hv, add_zero]
    · intro v b hv hb
      have h0 := Submodule.zero_mem (T.H (v-(u+d)))
      rw [move, hz' _ hv _ (T.comp_mem hb (p.right_at u)) _ h0 _ hb (by simp)]
      refine Arr.ext ((hx.on hv h0).src.trans (hy.on hv hb).src.symm)
        ((hx.on hv h0).tgt.trans (hy.on hv hb).tgt.symm) (fun e => ?_)
      rw [Arr.add_apply ((hx.on hv h0).par (hy.on hv hb)), hx.zero_apply hv, zero_add]

theorem Reach.koszul (h : Reach F D) (k : Koszul F D u d s t) :
    Koszul F F.dom u d s t where
  toPencil := k.toPencil
  cancel hx hy es et := h.eq hx hy (k.cancel (hx.mono h.sub) (hy.mono h.sub)
    (es.mono h.sub) (et.mono h.sub))
  lift hx hy he := by
    obtain ⟨z,hz,es,et⟩ := k.lift (hx.mono h.sub) (hy.mono h.sub) (he.mono h.sub)
    obtain ⟨w,hw,ew⟩ := h.extend hz
    have hs := k.left_at u
    have ht := k.right_at u
    exact ⟨w,hw,
      h.eq (hw.move hs) hx ((ew.move hs).trans es),
      h.eq (hw.move ht) hy ((ew.move ht).trans et)⟩

theorem koszul (hf : F.RawLex) (hu : u.Width F.supp)
    (hon : d.On F.supp) (hs : d.Step) (p : T.Pencil d s t) :
    Koszul F F.dom u d s t :=
  (reach_tail hf (u+d+d+d) (((hu.on.add hon).add hon).add hon)).koszul
    (koszul_high p hs (fun _ hv => hv.2))

/-! Cone equalizers

Although cones have infinitely many legs, equality between two cones
is tested by a single cut on the source. -/

omit [T.Laws] in
theorem diff_kernel {Y Z : C.Ob} {f g h : C.Arr}
    (hf : Arr.On f X Y) (hg : Arr.On g X Y) (hh : Arr.On h Z X) :
    f.comp h = g.comp h ↔ h.im ≤ (f-g).ker := by
  constructor
  · intro e y hy
    obtain ⟨x,-,rfl⟩ := Arr.mem_im.mp hy
    refine Arr.mem_ker.mpr ⟨by rw [Arr.src_sub, hf.src]; exact hh.apply_mem x,?_⟩
    rw [Arr.sub_apply (hf.par hg), sub_eq_zero]
    exact Arr.congr_apply e x
  · intro e
    refine Arr.ext rfl (hf.tgt.trans hg.tgt.symm) (fun x => ?_)
    have hx := (Arr.mem_ker.mp (e (h.apply_mem_im x))).2
    rw [Arr.sub_apply (hf.par hg), sub_eq_zero] at hx
    exact hx

theorem eqCone_of_one (hx : Cone F D X u x) (hy : Cone F D X u y) (hu : u ∈ D) :
    EqCone D u x y ↔ x u 1 = y u 1 := by
  refine ⟨fun h => h.eq hu (T.one_at u), fun h => ⟨?_⟩⟩
  intro v f hv hf
  rw [← hx.one hu hv hf, ← hy.one hu hv hf, h]

def HasTest (F : Pen T C) (u : HMat ℕ) : Prop :=
  ∀ X x y, Cone F F.dom X u x → Cone F F.dom X u y →
    ∃ U : C.Cut, U ≤ X.full ∧ ∀ Z f, (Arr.On f Z X) →
      (EqCone F.dom u (pre x f) (pre y f) ↔ f.im ≤ U)

theorem Koszul.hasTest (k : Koszul F F.dom u d s t) (ih : HasTest F (u+d)) :
    HasTest F u := by
  intro X x y hx hy
  have hs := k.left_at u
  have ht := k.right_at u
  obtain ⟨U,hU,h⟩ := ih X _ _ (hx.move hs) (hy.move hs)
  obtain ⟨V,-,i⟩ := ih X _ _ (hx.move ht) (hy.move ht)
  refine ⟨U ⊓ V, inf_le_left.trans hU, fun Z f hf => ?_⟩
  rw [le_inf_iff, ← h Z f hf, ← i Z f hf]
  exact ⟨fun e => ⟨e.move hs, e.move ht⟩,
    fun e => k.cancel (hx.pre hf) (hy.pre hf) e.1 e.2⟩

theorem hasTest (hf : F.RawLex) (hu : u.Width F.supp) : HasTest F u := by
  refine descend_all hf (HasTest F) ?_ ?_ ?_ u hu
  · intro he u X x y _ _
    refine ⟨X.full, le_rfl, fun Z f hf => ⟨fun _ => by rw [← hf.tgt]; exact f.im_le_full, fun _ => ⟨?_⟩⟩⟩
    intro v _ hv
    rw [he] at hv
    exact hv.elim
  · intro u hu X x y hx hy
    have hx' := hx.on hu (T.one_at u)
    have hy' := hy.on hu (T.one_at u)
    exact ⟨(x u 1 - y u 1).ker, by simpa only [Arr.src_sub, hx'.src] using (x u 1 - y u 1).ker_le_full, fun Z f hf =>
      (eqCone_of_one (hx.pre hf) (hy.pre hf) hu).trans (diff_kernel hx' hy' hf)⟩
  · intro _ _ _ _ hu hon hs p
    exact (koszul hf hu hon hs p).hasTest

omit [T.Laws] in
theorem HasTest.equalizer [C.Reg] (h : HasTest F u)
    (hx : Cone F F.dom X u x) (hy : Cone F F.dom X u y) :
    ∃ Z i, (Arr.On i Z X) ∧ i.Mono ∧ EqCone F.dom u (pre x i) (pre y i) ∧
      ∀ A f, (Arr.On f A X) → EqCone F.dom u (pre x f) (pre y f) →
        ∃ g, (Arr.On g A Z) ∧ i.comp g = f := by
  obtain ⟨U,hU,eq⟩ := h X x y hx hy
  have hi := X.incl_on U
  have hm := X.mono_incl U
  have he := Ob.im_incl hU
  refine ⟨_,_,hi,hm,(eq _ _ hi).mpr he.le,?_⟩
  intro A f hf ef
  obtain ⟨g,hg,e⟩ := (Arr.exists_comp_eq_iff hm (hf.tgt.trans hi.tgt.symm)).mpr (((eq A f hf).mp ef).trans he.ge)
  exact ⟨g,⟨hg.src.trans hf.src,hg.tgt.trans hi.src⟩,e⟩

end Conjectures.Bsd.TowerUnified.Pen.Proof
