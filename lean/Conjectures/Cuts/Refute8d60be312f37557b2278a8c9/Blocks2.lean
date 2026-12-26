import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Blocks

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- C02.PP.Spell -/
noncomputable section FromC02PPSpell

section
noncomputable section
namespace Conjectures.Bsd.BookModel.PP

open Form Mat Layout

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}

structure Spell (X : Tile ι τ) (A : Rows ι) (L : Layout τ) where
  S : Rows ι
  C : Rows ι
  x : X S L
  q : Mat S (C.sum A)
  bal : Bal C A
  proj : Proj q

namespace Spell

def den (s : Spell X A L) : Form X A L :=
  Form.pre inr (im s.q (atom s.x))

def check (s : Spell X A L) : Mat s.S s.C := (Mat.comp fst s.q)
def out (s : Spell X A L) : Mat s.S A := (Mat.comp snd s.q)

lemma check_proj (s : Spell X A L) : Proj s.check :=
  (Proj.std s.bal).comp s.proj

lemma out_proj (s : Spell X A L) : Proj s.out :=
  (Proj.std₂ s.bal).comp s.proj

lemma mem_den {s : Spell X A L} {m : Model X L Z} {a} :
    a ∈ s.den m ↔ ∃ b ∈ m s.x, (Mat.comp s.check b) = 0 ∧ (Mat.comp s.out b) = a := by
  rw [den, mem_pre, mem_im, atom_eval]
  refine exists_congr fun b => and_congr_right' ?_
  simp only [check, out, assoc]
  constructor
  · intro h; simp [h]
  · rintro ⟨h,k⟩
    exact ext_into (by simpa) (by simpa)

def lift (s : Spell X A L) (t : ℝ) : Spell X A L :=
  { s with x := X.lift s.x t }

def rel (s : Spell X A L) (r : L.Hom M) : Spell X A M :=
  { s with x := X.rel r s.x }

lemma lift_den (s : Spell X A L) (t) : (s.lift t).den = s.den.lift t := rfl

lemma rel_den (s : Spell X A L) (r : L.Hom M) : (s.rel r).den = s.den.rel r := rfl

def pad {f : Mat S A} (h : Proj f) (x : X S L) : Spell X A L where
  S := S.sum S
  C := S
  x := X.sum x x
  q := Mat.id.diag f
  bal := h.bal
  proj := h.diag_right h.bal

lemma pad_den {f : Mat S A} (h : Proj f) (x : X S L) :
    (pad h x).den = im f (atom x) := by
  dsimp [pad, den]
  rw [← sum_atom, im_diag_sum, pre_inr_sum]

def post (s : Spell X A L) (f : Mat A B) (b : Bal A B)
    (h : Proj ((Mat.comp (Mat.id.diag f) s.q))) : Spell X B L :=
  ⟨s.S, s.C, s.x, (Mat.comp (Mat.id.diag f) s.q), s.bal.trans b, h⟩

def iso (s : Spell X A L) (e : Iso A B) : Spell X B L :=
  s.post e.hom e.bal (s.proj.post ((Iso.refl _).diag e))

def project (s : Spell X A L) {f : Mat A B} (h : Proj f) : Spell X B L :=
  s.post f h.bal ((h.diag_right (s.bal.trans h.bal)).comp s.proj)

lemma post_den (s : Spell X A L) (f : Mat A B) (b : Bal A B) (h) :
    (s.post f b h).den = im f s.den := by
  refine ext_mem fun m a => ?_
  simp only [mem_den, mem_im, post, check, out, assoc, fst_diag_assoc, snd_diag_assoc, id_comp]
  constructor
  · exact fun ⟨u, hu, e, k⟩ => ⟨_, ⟨u, hu, e, rfl⟩, k⟩
  · rintro ⟨_, ⟨u, hu, e, rfl⟩, k⟩
    exact ⟨u, hu, e, k⟩

lemma iso_den (s : Spell X A L) (e : Iso A B) :
    (s.iso e).den = im e.hom s.den :=
  post_den ..

lemma project_den (s : Spell X A L) {f : Mat A B} (h : Proj f) :
    (s.project h).den = im f s.den :=
  post_den ..

def restrict (s : Spell X (A.sum B) L) (b : Bal A B) : Spell X B L where
  S := s.S
  C := s.C.sum A
  x := s.x
  q := (Mat.comp ((Iso.sumAssoc ..).inv) s.q)
  bal := (s.bal.trans b.left).right.trans b
  proj := s.proj.post (Iso.sumAssoc ..).symm

lemma restrict_den (s : Spell X (A.sum B) L) (b : Bal A B) :
    (s.restrict b).den = Form.pre inr s.den := by
  dsimp [den, restrict]
  rw [im_comp, ← Iso.symm_hom, im_iso_eq_pre, Iso.symm_inv, ← pre_comp, ← pre_comp]
  congr 1
  repeat' apply ext_into
  all_goals simp [Iso.sumAssoc]

def sum (s : Spell X A L) (t : Spell X B L) (b : Bal A B) :
    Spell X (A.sum B) L where
  S := s.S.sum t.S
  C := s.C.sum t.C
  x := X.sum s.x t.x
  q := (Mat.comp ((Iso.shuffle ..).hom) (s.q.diag t.q))
  bal := (((s.bal.trans b).trans t.bal.symm).left.trans s.bal).trans b.left.symm
  proj := (s.proj.diag t.proj (s.bal.right.trans (b.trans t.bal.right.symm))).post _

lemma sum_bal (s : Spell X A L) (t : Spell X B L) (b : Bal A B) : Bal s.S t.S :=
  (s.out_proj.bal.trans b).trans t.out_proj.bal.symm

lemma sum_den (s : Spell X A L) (t : Spell X B L) (b : Bal A B) :
    (s.sum t b).den = s.den.sum t.den := by
  dsimp [den, sum]
  rw [← sum_atom, im_comp, im_diag_sum, im_iso_eq_pre]
  refine ext_mem fun m a => ?_
  rw [mem_pre, mem_pre, mem_sum, mem_sum, mem_pre, mem_pre]
  have h : (Mat.comp fst (Mat.comp ((Iso.shuffle s.C A t.C B).inv) (Mat.comp inr a))) = (Mat.comp inr (Mat.comp fst a)) :=
    ext_into (by simp [Iso.shuffle]) (by simp [Iso.shuffle])
  have k : (Mat.comp snd (Mat.comp ((Iso.shuffle s.C A t.C B).inv) (Mat.comp inr a))) = (Mat.comp inr (Mat.comp snd a)) :=
    ext_into (by simp [Iso.shuffle]) (by simp [Iso.shuffle])
  rw [h, k]

def tail (s : Spell X A L) (z : X Z M) : Spell X (A.prod Z) ((Layout.append L M)) where
  S := s.S.prod Z
  C := s.C.prod Z
  x := X.ten s.x z
  q := (Mat.comp ((Iso.addProd ..).hom) (Mat.prod s.q .id))
  bal := s.bal.prod .rfl
  proj := (s.proj.prod_right Z).post _

lemma tail_den (s : Spell X A L) (z : X Z M) :
    (s.tail z).den = s.den.ten (atom z) := by
  dsimp [den, tail]
  rw [im_comp, im_iso_eq_pre, ← pre_comp, pre_ten_atom, im_ten_atom, atom_ten_atom]
  simp [Iso.addProd]

end Spell

abbrev Topic (X : Tile ι τ) := ∀ ⦃A L⦄, X A L → Prop

def Valid (G : Topic X) (P : Form X A L) : Prop :=
  ∃ s : Spell X A L, G s.x ∧ s.den = P

structure Kit (G : Topic X) : Prop where
  rel {A : Rows ι} {L M : Layout τ} {x : X A L} (hx : G x) (r : L.Hom M) : G (X.rel r x)
  lift {A : Rows ι} {L : Layout τ} {x : X A L} (hx : G x) (t) : G (X.lift x t)
  sum {A B : Rows ι} {L : Layout τ} {x : X A L} {y : X B L} (hx : G x) (hy : G y) (b : Bal A B) :
    G (X.sum x y)

namespace Valid

variable {G : Topic X} {P : Form X A L}

lemma mono {G' : Topic X} (hP : Valid G P)
    (h : ∀ ⦃A L⦄ ⦃x : X A L⦄, G x → G' x) :
    Valid G' P :=
  hP.imp fun _ => And.imp_left (fun hx => h hx)

lemma iso (hP : Valid G P) (e : Iso A B) : Valid G (im e.hom P) := by
  obtain ⟨s, h, rfl⟩ := hP
  exact ⟨s.iso e, h, s.iso_den e⟩

lemma gate (hP : Valid G P) (g : A.Gate B) : Valid G (im (.gate g) P) :=
  hP.iso (.gate g)

lemma project (hP : Valid G P) {f : Mat A B} (p : Proj f) :
    Valid G (im f P) := by
  obtain ⟨s, h, rfl⟩ := hP
  exact ⟨s.project p, h, s.project_den p⟩

lemma restrict {P : Form X (A.sum B) L} (hP : Valid G P) (b : Bal A B) :
    Valid G (Form.pre inr P : Form X B L) := by
  obtain ⟨s, h, rfl⟩ := hP
  exact ⟨s.restrict b, h, s.restrict_den b⟩

lemma kernel (hP : Valid G P) {f : Mat A B} {i : Mat C A} (g : Grade f i) :
    Valid G (Form.pre i P) := by
  obtain ⟨e, -, rfl⟩ := g.chart
  rw [pre_comp, ← im_iso_eq_pre]
  exact (hP.iso e).restrict g.bal

lemma rel (hP : Valid G P) (k : Kit G) (r : L.Hom M) :
    Valid G (P.rel r) := by
  obtain ⟨s, h, rfl⟩ := hP
  exact ⟨s.rel r, k.rel h r, rfl⟩

lemma lift (hP : Valid G P) (k : Kit G) (t) :
    Valid G (P.lift t) := by
  obtain ⟨s, h, rfl⟩ := hP
  exact ⟨s.lift t, k.lift h t, rfl⟩

lemma sum (hP : Valid G P) {Q : Form X B L} (hQ : Valid G Q) (k : Kit G) (b : Bal A B) :
    Valid G (P.sum Q) := by
  obtain ⟨s, h, rfl⟩ := hP
  obtain ⟨t, g, rfl⟩ := hQ
  exact ⟨s.sum t b, k.sum h g (s.sum_bal t b), s.sum_den t b⟩

lemma sup (hP : Valid G P) {Q : Form X A L} (hQ : Valid G Q) (k : Kit G) :
    Valid G (P ⊔ Q) := by
  rw [← im_add]
  exact (hP.sum hQ k .rfl).project (.add _)

lemma inf (hP : Valid G P) {Q : Form X A L} (hQ : Valid G Q) (k : Kit G) :
    Valid G (P ⊓ Q) := by
  rw [← pre_diff]
  exact (hP.sum hQ k .rfl).kernel (.shear _)

lemma projected (k : Kit G) {x : X S L} (hx : G x) {f : Mat S A} (h : Proj f) :
    Valid G (im f (atom x)) :=
  ⟨Spell.pad h x, k.sum hx hx .rfl, Spell.pad_den h x⟩

lemma atom (k : Kit G) {x : X A L} (hx : G x) : Valid G (atom x) := by
  rw [← im_fst_sum (Form.atom x) (Form.atom x), sum_atom]
  exact projected k (k.sum hx hx .rfl) (.std .rfl)

end Valid

abbrev Env.topic (E : Env X) : Topic X := @Env.Gen _ _ _ E

lemma Env.kit (E : Env X) [E.Laws] : Kit E.topic :=
  ⟨Env.Gen.rel, Env.Gen.lift, fun hx hy => Env.Gen.sum hx hy⟩

variable {E : Env X} [E.Laws]

lemma Valid.ten_atom {P : Form X A L} (hP : Valid E.topic P)
    {y : X B M} (hy : E.Gen y) :
    Valid E.topic (P.ten (Form.atom y)) := by
  obtain ⟨s, h, rfl⟩ := hP
  exact ⟨s.tail y, Env.Gen.ten h hy, s.tail_den y⟩

lemma Valid.ten {P : Form X A L} {Q : Form X B M}
    (hP : Valid E.topic P) (hQ : Valid E.topic Q) :
    Valid E.topic (P.ten Q) := by
  obtain ⟨t, h, rfl⟩ := hQ
  rw [Spell.den, ten_pre, ten_im]
  exact ((hP.ten_atom h).project (t.proj.prod_left A)).kernel
    ((Grade.std t.bal).prod_left A)

end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPSpell

/- C02.PP.Weight -/
noncomputable section FromC02PPWeight

section
noncomputable section
namespace Conjectures.Bsd.BookModel.PP

open Mat Form Layout
open scoped ENNReal

variable {ι : Type 1} {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}

namespace Model

def hom (x : X A L) (y : X B L) : Submodule ℚ (Mat A B) :=
  { add_mem' hf hg := (X.push_add ..).trans (sup_le hf hg)
    carrier := { f | X.push f x ≤ y }
    zero_mem' := X.push_zero ..
    smul_mem' _ _ hf := (X.push_smul ..).trans hf }

def free (x : X A L) (a : Mat Z A) : Model X L Z where
  eval y := (hom x y).map a.pre
  map := by
    rintro _ _ _ _ f h _ ⟨g, hg, rfl⟩
    exact ⟨(Mat.comp f g), (X.push_comp f g x).trans_le ((X.push_mono f hg).trans h), assoc ..⟩

lemma mem_free {x : X A L} {a : Mat Z A} {y : X B L} {b} :
    b ∈ free x a y ↔ ∃ f, X.push f x ≤ y ∧ (Mat.comp f a) = b := Iff.rfl

lemma free_gen (x : X A L) (a : Mat Z A) : a ∈ free x a x :=
  mem_free.mpr ⟨Mat.id, (X.push_id x).le, id_comp a⟩

end Model

variable [Nonempty ι]

namespace Spell

variable {s t : Spell X A L}

lemma witness (h : s.den ≤ t.den) :
    ∃ (f : Mat s.S t.S) (u : Mat s.C (t.C.sum A)), X.push f s.x ≤ t.x ∧
      (Mat.comp t.q f) = (Mat.comp inr s.out) + (Mat.comp u s.check) := by
  obtain ⟨g, hg⟩ := s.check_proj.split
  let a := Mat.id - (Mat.comp g s.check)
  have ca : (Mat.comp s.check a) = 0 := by
    dsimp [a]
    rw [comp_sub, comp_id, ← assoc, hg, id_comp, sub_self]
  have k : (Mat.comp s.out a) ∈ s.den (Model.free s.x a) :=
    mem_den.mpr ⟨a, Model.free_gen .., ca, rfl⟩
  have l := h _ k
  rw [den, mem_pre, mem_im] at l
  obtain ⟨_, hb, e⟩ := l
  obtain ⟨f, hf, rfl⟩ := Model.mem_free.mp hb
  let d := (Mat.comp t.q f) - (Mat.comp inr s.out)
  have hd : (Mat.comp d a) = 0 := by simpa [d] using sub_eq_zero.mpr e
  rw [show a = Mat.id - (Mat.comp g s.check) from rfl, comp_sub, comp_id, sub_eq_zero, ← assoc] at hd
  exact ⟨f, (Mat.comp d g), hf, sub_eq_iff_eq_add'.mp hd⟩

variable {J : ℝ} {r : Rank X}

def weight (r : Rank X) (s : Spell X A L) : ℝ :=
  (r (X.push s.q s.x)).toReal - (r (X.push s.check s.x)).toReal

lemma bound (hr : IsRank X J r) (h : s.den ≤ t.den) :
    r (X.push s.q s.x) + r (X.push t.check t.x) ≤
      r (X.push t.q t.x) + r (X.push s.check s.x) := by
  obtain ⟨f, u, hf, k⟩ := witness h
  let Y := X.push t.q t.x
  let F := X.sum Y (X.push s.check s.x)
  let v : Mat ((t.C.sum A).sum s.C) (t.C.sum A) := fst - (Mat.comp u snd)
  let p := (snd.pair ((Mat.comp snd v))).pair ((Mat.comp fst v))
  let w := ((Mat.comp t.q f)).pair s.check
  have vw : (Mat.comp v w) = (Mat.comp inr s.out) := by
    simp only [v, w, sub_comp, assoc, fst_pair, snd_pair, k, add_sub_cancel_right]
  have pw : (Mat.comp p w) = (Mat.comp inl s.q) := by
    apply ext_into
    · apply ext_into
      · simp [p, w, check]
      · simp [p, vw, out]
    · simp [p, vw]
  have hw : X.push w s.x ≤ F :=
    (X.push_pair_le ..).trans (X.sum_mono
      ((X.push_comp ..).trans_le (X.push_mono t.q hf)) le_rfl)
  have left : X.push inl (X.push s.q s.x) ≤ X.push p F := by
    rw [← X.push_comp, ← pw, X.push_comp]
    exact X.push_mono p hw
  have right : X.push t.check t.x ≤ X.push snd (X.push p F) := by
    apply le_trans _ (X.push_mono snd (X.push_mono p (X.inl_le ..)))
    rw [check, X.push_comp, ← X.push_comp p, ← X.push_comp snd]
    simp [p, v, Y]
  have bal := s.bal.right.trans t.bal.symm
  have tri := hr.triangular bal (X.push s.q s.x) (X.push p F)
  rw [sup_eq_right.mpr left] at tri
  have b := t.bal.right.trans s.bal.symm
  rw [← hr.sum b]
  exact (add_le_add le_rfl (hr.mono right)).trans
    (tri.trans (hr.push ((b.right.trans s.bal.left.symm).trans bal.left.symm) p F))

lemma weight_mono (hr : IsRank X J r) (hs : r s.x ≠ ⊤) (ht : r t.x ≠ ⊤)
    (h : s.den ≤ t.den) : s.weight r ≤ t.weight r := by
  have sq := hr.push_finite hs s.proj.bal s.q
  have tq := hr.push_finite ht t.proj.bal t.q
  have sc := hr.push_finite hs s.check_proj.bal s.check
  have tc := hr.push_finite ht t.check_proj.bal t.check
  rw [weight, weight, le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add, ← ENNReal.toReal_add sq tc,
    ← ENNReal.toReal_add tq sc]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨tq, sc⟩) (bound hr h)

end Spell

omit [Nonempty ι] in
abbrev FiniteTopic (r : Rank X) : Topic X := fun _ _ x => r x ≠ ⊤

open scoped Classical in
def w (r : Rank X) (P : Form X A L) : ℝ :=
  if h : Valid (FiniteTopic r) P then h.choose.weight r else 0

namespace IsRank

variable {J : ℝ} {r : Rank X} (hr : IsRank X J r)
variable {P P' : Form X A L}
include hr

lemma kit : Kit (FiniteTopic r) where
  sum hx hy := hr.sum_finite hx hy
  lift hx := hr.lift_finite hx
  rel {_ _ _ x} hx g := (hr.rel g x).trans_ne hx

lemma w_den (s : Spell X A L) (hs : r s.x ≠ ⊤) : w r s.den = s.weight r := by
  have h : Valid (FiniteTopic r) s.den := ⟨s,hs,rfl⟩
  rw [w, dite_eq_left h]
  obtain ⟨k, e⟩ := h.choose_spec
  exact le_antisymm (Spell.weight_mono hr k hs e.le) (Spell.weight_mono hr hs k e.ge)

lemma w_mono (hP : Valid (FiniteTopic r) P) (hP' : Valid (FiniteTopic r) P')
    (h : P ≤ P') : w r P ≤ w r P' := by
  obtain ⟨s,hs,rfl⟩ := hP
  obtain ⟨t,ht,rfl⟩ := hP'
  rw [hr.w_den s hs, hr.w_den t ht]
  exact Spell.weight_mono hr hs ht h

lemma w_proj {x : X S L} (hx : r x ≠ ⊤) {f : Mat S A} (h : Proj f) :
    w r (im f (atom x)) = (r (X.push f x)).toReal := by
  rw [← Spell.pad_den h, hr.w_den _ (hr.sum_finite hx hx .rfl)]
  simp only [Spell.weight, Spell.check, Spell.pad, fst_diag, id_comp]
  rw [X.fst_sum, X.diag_sum, X.push_id, hr.sum h.bal,
    ENNReal.toReal_add hx (hr.push_finite hx h.bal f)]
  exact add_sub_cancel_left ..

lemma w_atom {x : X A L} (hx : r x ≠ ⊤) :
    w r (atom x) = (r x).toReal := by
  rw [← im_fst_sum (atom x) (atom x), sum_atom,
    hr.w_proj (hr.sum_finite hx hx .rfl) (.std .rfl), X.fst_sum]

lemma w_iso (hP : Valid (FiniteTopic r) P) (e : Iso A B) :
    w r (im e.hom P) = w r P := by
  obtain ⟨s,hs,rfl⟩ := hP
  rw [← Spell.iso_den, hr.w_den (s.iso e) hs, hr.w_den _ hs]
  simp only [Spell.weight, Spell.check, Spell.iso, Spell.post, fst_diag_assoc, id_comp]
  rw [← Iso.refl_hom, ← Iso.diag_hom, hr.push_comp_iso]

lemma w_rel (hP : Valid (FiniteTopic r) P) (g : L.Hom M) :
    w r (P.rel g) = w r P := by
  obtain ⟨s,hs,rfl⟩ := hP
  rw [← Spell.rel_den, hr.w_den (s.rel g) (hr.kit.rel hs g), hr.w_den s hs]
  simp only [Spell.weight, Spell.check, Spell.rel, ← X.rel_push, hr.rel]

lemma w_lift (hP : Valid (FiniteTopic r) P) (t) :
    w r (P.lift t) = Real.exp (t / J) * w r P := by
  obtain ⟨s,hs,rfl⟩ := hP
  rw [← Spell.lift_den, hr.w_den (s.lift t) (hr.kit.lift hs t), hr.w_den s hs]
  dsimp [Spell.weight, Spell.check, Spell.lift]
  rw [X.push_lift, X.push_lift, hr.lift, hr.lift, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_sub]

lemma w_std {P : Form X (A.sum B) L} (hP : Valid (FiniteTopic r) P) (b : Bal A B) :
    w r P = w r (im fst P) + w r (Form.pre inr P) := by
  obtain ⟨s, hs, rfl⟩ := hP
  let p := Proj.std b
  rw [← Spell.project_den s p, ← Spell.restrict_den s b,
    hr.w_den s hs, hr.w_den (s.project p) hs, hr.w_den (s.restrict b) hs]
  simp only [Spell.weight, Spell.check, Spell.project, Spell.post, Spell.restrict,
    fst_diag_assoc, id_comp]
  have e : (Mat.comp fst (Mat.comp ((Iso.sumAssoc s.C A B).inv) s.q)) = (Mat.comp (Mat.id.diag fst) s.q) :=
    ext_into (by simp [Iso.sumAssoc]) (by simp [Iso.sumAssoc])
  rw [e, ← Iso.symm_hom, hr.push_comp_iso]
  rw [add_comm, sub_add_sub_cancel]

lemma w_grade (hP : Valid (FiniteTopic r) P) {f : Mat A B} {i : Mat C A} (g : Grade f i) :
    w r P = w r (im f P) + w r (Form.pre i P) := by
  obtain ⟨e,rfl,rfl⟩ := g.chart
  rw [im_comp, pre_comp, ← im_iso_eq_pre, ← hr.w_std (hP.iso e) g.bal, hr.w_iso hP]

lemma w_sum (hP : Valid (FiniteTopic r) P) {Q : Form X B L}
    (hQ : Valid (FiniteTopic r) Q) (b : Bal A B) :
    w r (P.sum Q) = w r P + w r Q := by
  rw [hr.w_std (hP.sum hQ hr.kit b) b, im_fst_sum, pre_inr_sum]

lemma w_modular (hP : Valid (FiniteTopic r) P) (hP' : Valid (FiniteTopic r) P') :
    w r (P ⊔ P') + w r (P ⊓ P') = w r P + w r P' := by
  rw [← hr.w_sum hP hP' .rfl, hr.w_grade (hP.sum hP' hr.kit .rfl) (.shear A), im_add, pre_diff]

lemma boost (hP : Valid (FiniteTopic r) P) {r' : Rank X} (hr' : IsRank X J r') (z : X Z N)
    (hz : ∀ ⦃A L⦄ (x : X A L), r' (X.ten x z) = r x) :
    Valid (FiniteTopic r') (P.ten (atom z)) ∧ w r' (P.ten (atom z)) = w r P := by
  obtain ⟨s,hs,rfl⟩ := hP
  rw [← Spell.tail_den]
  have ht : r' (s.tail z).x ≠ ⊤ := (hz s.x).trans_ne hs
  refine ⟨⟨_, ht, rfl⟩, ?_⟩
  rw [hr'.w_den _ ht, hr.w_den s hs]
  dsimp [Spell.weight, Spell.check, Spell.tail]
  have e : (Mat.comp fst (Mat.comp ((Iso.addProd s.C A Z).hom) (Mat.prod s.q .id))) = (Mat.prod (((Mat.comp fst s.q))) .id) := by
    simp [Iso.addProd]
  rw [e, hr'.push_comp_iso, X.push_ten, X.push_ten, X.push_id, hz, hz]

end IsRank

lemma Valid.finite {E : Env X} [E.Laws] {P : Form X A L} (hP : Valid E.topic P)
    {J} (hJ : 0 < J) :
    Valid (FiniteTopic (E.rank J)) P :=
  hP.mono (fun _ _ _ h => (Env.Gen.fair h).rank hJ)

end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPWeight

/- C02.PP.Obj -/
noncomputable section FromC02PPObj

section
noncomputable section
namespace Conjectures.Bsd.BookModel.PP

open Mat Layout

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}

structure Obj (E : Env X) (A : Rows ι) (L : Layout τ) where
  val : Form X A L
  valid : Valid E.topic val

namespace Obj

variable {E : Env X}

lemma ext {P Q : Obj E A L} (h : P.val = Q.val) : P = Q := by
  cases P; cases Q
  cases h; rfl

variable [E.Laws]

instance : Lattice (Obj E A L) where
  le P Q := P.val ≤ Q.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h k := ext (le_antisymm h k)
  sup P Q := ⟨_, P.valid.sup Q.valid E.kit⟩
  inf P Q := ⟨_, P.valid.inf Q.valid E.kit⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf

lemma le_val {P Q : Obj E A L} : P ≤ Q ↔ P.val ≤ Q.val := Iff.rfl

@[simp] lemma sup_val (P Q : Obj E A L) : (P ⊔ Q).val = P.val ⊔ Q.val := rfl
@[simp] lemma inf_val (P Q : Obj E A L) : (P ⊓ Q).val = P.val ⊓ Q.val := rfl

def atom {x : X A L} (hx : E.Gen x) : Obj E A L :=
  ⟨Form.atom x, .atom E.kit hx⟩

instance : Zero (Obj E A L) := ⟨atom (Env.Laws.gen_o ..)⟩

def lift (P : Obj E A L) (t : ℝ) : Obj E A L :=
  ⟨_, P.valid.lift E.kit t⟩

def iso (e : Iso A B) (P : Obj E A L) : Obj E B L :=
  ⟨_, P.valid.iso e⟩

def rel (r : L.Hom M) (P : Obj E A L) : Obj E A M :=
  ⟨_, P.valid.rel E.kit r⟩

def move (e : Iso A B) (r : L.Hom M) (P : Obj E A L) : Obj E B M :=
  rel r (iso e P)

def gate (g : A.Gate B) (r : L.Hom M) (P : Obj E A L) : Obj E B M :=
  move (.gate g) r P

def sum (b : Bal A B) (P : Obj E A L) (Q : Obj E B L) : Obj E (A.sum B) L :=
  ⟨_, P.valid.sum Q.valid E.kit b⟩

def ten (P : Obj E A L) (Q : Obj E B M) : Obj E (A.prod B) ((Layout.append L M)) :=
  ⟨_, P.valid.ten Q.valid⟩

def proj {p : Mat S A} (h : Proj p) (P : Obj E S L) : Obj E A L :=
  ⟨_, P.valid.project h⟩

def ker {p : Mat S A} {i : Mat B S} (h : Grade p i) (P : Obj E S L) : Obj E B L :=
  ⟨_, P.valid.kernel h⟩

variable {x : X A L} {p : Mat S A} {i : Mat B S}

@[simp] lemma atom_val (hx : E.Gen x) : (atom hx).val = Form.atom x := rfl
@[simp] lemma zero_val : (0 : Obj E A L).val = Form.atom (X A L).o := rfl

@[simp] lemma lift_val (P : Obj E A L) (t) : (lift P t).val = P.val.lift t := rfl

@[simp] lemma rel_val (r : L.Hom M) (P : Obj E A L) : (rel r P).val = P.val.rel r := rfl

omit [E.Laws] in
@[simp] lemma iso_val (e : Iso A B) (P : Obj E A L) :
    (iso e P).val = P.val.im e.hom := rfl

@[simp] lemma move_val (e : Iso A B) (r : L.Hom M) (P : Obj E A L) :
    (move e r P).val = (P.val.im e.hom).rel r := rfl

@[simp] lemma gate_val (g : A.Gate B) (r : L.Hom M) (P : Obj E A L) :
    (gate g r P).val = (P.val.im (.gate g)).rel r := rfl

@[simp] lemma sum_val (b : Bal A B) (P : Obj E A L) (Q : Obj E B L) :
    (sum b P Q).val = P.val.sum Q.val := rfl

@[simp] lemma ten_val (P : Obj E A L) (Q : Obj E B M) :
    (ten P Q).val = P.val.ten Q.val := rfl

omit [E.Laws] in
@[simp] lemma proj_val (h : Proj p) (P : Obj E S L) : (proj h P).val = P.val.im p := rfl
omit [E.Laws] in
@[simp] lemma ker_val (h : Grade p i) (P : Obj E S L) : (ker h P).val = P.val.pre i := rfl

lemma lift_zero (P : Obj E A L) : lift P 0 = P := ext (Form.lift_zero _)
lemma lift_lift (P : Obj E A L) (s t) : lift (lift P s) t = lift P (s+t) :=
  ext (Form.lift_lift ..)

lemma lift_sup (P Q : Obj E A L) (t) : lift (P ⊔ Q) t = lift P t ⊔ lift Q t := rfl
lemma lift_inf (P Q : Obj E A L) (t) : lift (P ⊓ Q) t = lift P t ⊓ lift Q t := rfl

lemma mono_lift (t) {P Q : Obj E A L} (h : P ≤ Q) : lift P t ≤ lift Q t :=
  Form.mono_lift t h

lemma lift_mono (P : Obj E A L) : Monotone P.lift := P.val.lift_mono

lemma lift_atom (hx : E.Gen x) (t) : lift (atom hx) t = atom (hx.lift t) := rfl

lemma atom_mono (hx : E.Gen x) {y : X A L} (hy : E.Gen y) (h : x ≤ y) :
    atom hx ≤ atom hy := Form.atom_mono h

lemma origin : atom (Env.Laws.gen_o (E := E) A L) = 0 := rfl

lemma rel_atom (r : L.Hom M) (hx : E.Gen x) :
    rel r (atom hx) = atom (hx.rel r) := rfl

lemma iso_atom (e : Iso A B) (hx : E.Gen x) :
    iso e (atom hx) = atom (hx.iso e) := ext (Form.im_iso_atom e x)

lemma sum_atom (b : Bal A B) (hx : E.Gen x) {y : X B L} (hy : E.Gen y) :
    sum b (atom hx) (atom hy) = atom (hx.sum hy b) :=
  ext (Form.sum_atom ..)

lemma move_atom (e : Iso A B) (r : L.Hom M) (hx : E.Gen x) :
    move e r (atom hx) = atom ((hx.iso e).rel r) := by
  rw [move, iso_atom, rel_atom]

lemma move_lift (e : Iso A B) (r : L.Hom M) (P : Obj E A L) (t) :
    move e r (P.lift t) = (move e r P).lift t :=
  ext (Form.rel_lift r (P.val.im e.hom) t)

lemma move_sup (e : Iso A B) (r : L.Hom M) (P Q : Obj E A L) :
    move e r (P ⊔ Q) = move e r P ⊔ move e r Q :=
  ext (by simp [Form.im_sup, Form.rel_sup])

lemma move_inf (e : Iso A B) (r : L.Hom M) (P Q : Obj E A L) :
    move e r (P ⊓ Q) = move e r P ⊓ move e r Q :=
  ext (by simp [Form.im_iso_inf, Form.rel_inf])

lemma move_trans (e : Iso A B) (r : L.Hom M) (f : Iso B C) (s : M.Hom N) (P : Obj E A L) :
    move (e.trans f) (r.trans s) P = move f s (move e r P) :=
  ext (by simp [Form.im_comp, Form.rel_trans, Form.rel_im])

lemma move_refl_left (r : L.Hom M) (P : Obj E A L) :
    move (.refl A) r P = rel r P :=
  ext (by simp)

lemma move_refl_right (e : Iso A B) (P : Obj E A L) :
    move e (.refl L) P = iso e P :=
  ext (Form.rel_id _)

lemma move_id (P : Obj E A L) : move (.refl _) (.refl _) P = P :=
  ext (by simp [Form.rel_id])

lemma iso_zero (e : Iso A B) : iso e (0 : Obj E A L) = 0 :=
  ext (by simp [Form.im_iso_atom, X.push_o_eq _ _ e.hom_inv])

lemma rel_zero (r : L.Hom M) : rel r (0 : Obj E A L) = 0 :=
  ext (by simp [Form.rel_atom, X.rel_o])

lemma move_zero (e : Iso A B) (r : L.Hom M) : move e r (0 : Obj E A L) = 0 := by
  rw [move, iso_zero, rel_zero]

lemma sum_zero (b : Bal A B) : sum b (0 : Obj E A L) 0 = 0 :=
  ext (by simp [Form.sum_atom, X.sum_o])

section
variable (b : Bal A B) (P P' : Obj E A L) (Q Q' : Obj E B L)

lemma sum_sup :
    sum b (P ⊔ P') (Q ⊔ Q') = sum b P Q ⊔ sum b P' Q' := ext (Form.sum_sup ..)

lemma sum_inf :
    sum b (P ⊓ P') (Q ⊓ Q') = sum b P Q ⊓ sum b P' Q' := ext (Form.sum_inf ..)

lemma sum_lift (t) : sum b (P.lift t) (Q.lift t) = (sum b P Q).lift t := rfl

lemma proj_sum : proj (.std b) (sum b P Q) = P := ext (Form.im_fst_sum ..)
lemma ker_sum : ker (.std b) (sum b P Q) = Q := ext (Form.pre_inr_sum ..)

end

lemma proj_lift (h : Proj p) (P : Obj E S L) (t) :
    proj h (P.lift t) = (proj h P).lift t := rfl

lemma ker_lift (h : Grade p i) (P : Obj E S L) (t) :
    ker h (P.lift t) = (ker h P).lift t := rfl

lemma proj_mono (h : Proj p) : Monotone (proj (E := E) (L := L) h) :=
  fun _ _ => Form.im_mono p

lemma ker_mono (h : Grade p i) : Monotone (ker (E := E) (L := L) h) :=
  fun _ _ => Form.pre_mono i

lemma proj_zero (h : Proj p) : proj h (0 : Obj E S L) = 0 := by
  obtain ⟨C,b,e,rfl⟩ := h.chart
  have k : proj h (0 : Obj E S L) = proj (.std b) (iso e 0) := ext (Form.im_comp ..)
  rw [k, iso_zero, ← sum_zero b, proj_sum]

lemma ker_zero (h : Grade p i) : ker h (0 : Obj E S L) = 0 := by
  obtain ⟨e,_,rfl⟩ := h.chart
  have k : ker h (0 : Obj E S L) = ker (.std h.bal) (iso e 0) :=
    ext (by simp [Form.pre_comp, Form.im_iso_eq_pre])
  rw [k, iso_zero, ← sum_zero h.bal, ker_sum]

lemma sup_via_sum (P Q : Obj E A L) : proj (.add A) (sum .rfl P Q) = P ⊔ Q :=
  ext (Form.im_add ..)

lemma inf_via_sum (P Q : Obj E A L) : ker (.shear A) (sum .rfl P Q) = P ⊓ Q :=
  ext (Form.pre_diff ..)

lemma ten_atom (hx : E.Gen x) {y : X B M} (hy : E.Gen y) :
    ten (atom hx) (atom hy) = atom (hx.ten hy) := ext (Form.atom_ten_atom ..)

lemma ten_zero : ten (0 : Obj E A L) (0 : Obj E B M) = 0 :=
  ext (by simp [Form.atom_ten_atom, X.ten_o])

lemma ten_mono {P P' : Obj E A L} {Q Q' : Obj E B M} (h : P ≤ P') (k : Q ≤ Q') :
    ten P Q ≤ ten P' Q' := Form.ten_mono h k

section

variable (P P' : Obj E A L) (Q Q' : Obj E B M)

lemma ten_unit : gate (.runit _) (.right _) (ten P 0) = P := ext (Form.unit _)

lemma swap_atom {y : X B M} (hy : E.Gen y) :
    gate (.swap _ _) (.swap _ _) (ten P (atom hy)) = ten (atom hy) P :=
  ext (Form.swap_atom ..)

lemma ten_assoc (R : Obj E C N) :
    gate (.assoc _ _ _) (.assoc _ _ _) (ten (ten P Q) R) = ten P (ten Q R) :=
  ext (Form.ten_assoc ..)

lemma ten_move (e : Iso A C) (f : Iso B D) {L' M' : Layout τ} (r : L.Hom L') (s : M.Hom M') :
    ten (move e r P) (move f s Q) = move (e.prod f) (r.append s) (ten P Q) :=
  ext (by simp [← Form.rel_ten, Form.ten_im_iso, Iso.prod_hom])

lemma ten_move_right (f : Iso B D) (s : M.Hom N) :
    ten P (move f s Q) = move ((Iso.refl _).prod f) ((Hom.refl _).append s) (ten P Q) := by
  rw [← ten_move, move_id]

lemma ten_sup : ten P (Q ⊔ Q') = ten P Q ⊔ ten P Q' := ext (Form.ten_sup ..)
lemma ten_inf : ten P (Q ⊓ Q') = ten P Q ⊓ ten P Q' := ext (Form.ten_inf ..)

lemma sup_ten_atom {y : X B M} (hy : E.Gen y) :
    ten (P ⊔ P') (atom hy) = ten P (atom hy) ⊔ ten P' (atom hy) :=
  ext (Form.sup_ten_atom ..)

lemma ten_lift (t) : ten P (Q.lift t) = (ten P Q).lift t := ext (Form.ten_lift ..)
lemma lift_ten (t) : ten (P.lift t) Q = (ten P Q).lift t := ext (Form.lift_ten ..)

end

lemma ten_proj (P : Obj E C L) (h : Proj p) (Q : Obj E S M) :
    ten P (proj h Q) = proj (h.prod_left C) (ten P Q) := ext (Form.ten_im ..)

lemma ten_ker (P : Obj E C L) (h : Grade p i) (Q : Obj E S M) :
    ten P (ker h Q) = ker (h.prod_left C) (ten P Q) := ext (Form.ten_pre ..)

lemma proj_ten_atom (h : Proj p) (P : Obj E S L) {y : X B M} (hy : E.Gen y) :
    ten (proj h P) (atom hy) = proj (h.prod_right B) (ten P (atom hy)) :=
  ext (Form.im_ten_atom ..)

lemma ker_ten_atom (h : Grade p i) (P : Obj E S L) {y : X C M} (hy : E.Gen y) :
    ten (ker h P) (atom hy) = ker (h.prod_right C) (ten P (atom hy)) :=
  ext (Form.pre_ten_atom ..)

lemma ten_proj_atom (hp : Proj p) {q : Mat T B} (hq : Proj q)
    {x : X S L} (hx : E.Gen x) {y : X T M} (hy : E.Gen y) :
    ten (proj hp (atom hx)) (proj hq (atom hy)) =
      proj (hp.prod hq) (atom (hx.ten hy)) := by
  rw [ten_proj, proj_ten_atom, ten_atom]
  exact ext (by simp [← Form.im_comp])

def Spot (P : Obj E A L) : Prop :=
  ∃ S, ∃ p : Mat S A, ∃ hp : Proj p, ∃ x : X S L, ∃ hx : E.Gen x, P = proj hp (atom hx)

lemma spot_proj (h : Proj p) {x : X S L} (hx : E.Gen x) : Spot (proj h (atom hx)) :=
  ⟨_, _, h, x, hx, rfl⟩

lemma spot_atom (hx : E.Gen x) : Spot (atom hx) := by
  rw [← proj_sum .rfl (atom hx) (atom hx), sum_atom]
  exact spot_proj ..

lemma spot_sup (hx : E.Gen x) {y : X A L} (hy : E.Gen y) :
    Spot (atom hx ⊔ atom hy) := by
  rw [← sup_via_sum, sum_atom]
  exact spot_proj ..

lemma Spot.project {P : Obj E S L} (s : Spot P) (h : Proj p) : Spot (proj h P) := by
  obtain ⟨_, _, g, x, hx, rfl⟩ := s
  exact ⟨_, _, h.comp g, x, hx, ext (Form.im_comp ..).symm⟩

lemma Spot.std {P : Obj E A L} (s : Spot P) :
    ∃ B, ∃ b : Bal A B, ∃ x : X (A.sum B) L, ∃ hx : E.Gen x, P = proj (.std b) (atom hx) := by
  obtain ⟨_, _, g, x, hx, rfl⟩ := s
  obtain ⟨_, b, e, rfl⟩ := g.chart
  refine ⟨_, b, _, hx.iso e, ?_⟩
  rw [← iso_atom e hx]
  exact ext (Form.im_comp ..)

lemma restrict (P : Obj E A L) :
    ∃ C, ∃ b : Bal C A, ∃ Y : Obj E (C.sum A) L, Spot Y ∧ P = ker (.std b) Y := by
  obtain ⟨s, h, k⟩ := P.valid
  exact ⟨_, s.bal, proj s.proj (atom h), spot_proj .., ext k.symm⟩

lemma generate (G : ∀ ⦃A⦄, Obj E A L → Prop)
    (base : ∀ {A} {x : X A L} (hx : E.Gen x), G (atom hx))
    (grade : ∀ {A B} (b : Bal A B) (P : Obj E (A.sum B) L), G P →
      G (proj (.std b) P) ∧ G (ker (.std b) P))
    (P : Obj E A L) : G P := by
  obtain ⟨_, b, Y, s, rfl⟩ := P.restrict
  apply (grade b Y _).2
  obtain ⟨_, c, x, hx, rfl⟩ := s.std
  exact (grade c _ (base hx)).1

lemma proj_ten_spot (h : Proj p) (P : Obj E S L) {Q : Obj E B M} (s : Spot Q) :
    ten (proj h P) Q = proj (h.prod_right B) (ten P Q) := by
  obtain ⟨_, _, g, x, hx, rfl⟩ := s
  rw [ten_proj, ten_proj, proj_ten_atom]
  exact ext (by simp [← Form.im_comp])

lemma ker_ten_le (h : Grade p i) (P : Obj E S L) (Q : Obj E C M) :
    ten (ker h P) Q ≤ ker (h.prod_right C) (ten P Q) := by
  rw [le_val, ten_val, ker_val, ker_val, ten_val]
  exact Form.ten_map i .id le_rfl (by rw [Form.pre_id])

end Obj
end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPObj

/- C02.PP.Regular -/
noncomputable section FromC02PPRegular

section
noncomputable section
namespace Conjectures.Bsd.BookModel.PP

open Obj

open Layout Filter
open scoped Topology

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}
variable {E : Env X} [E.Laws]

abbrev Value (E : Env X) := ∀ ⦃A L⦄, Obj E A L → ℝ

structure Regular (v : Value E) : Prop where
  mono {A : Rows ι} {L : Layout τ} {P Q : Obj E A L} (h : P ≤ Q) : v P ≤ v Q
  move_eq {A B : Rows ι} {L M : Layout τ}
    (e : Iso A B) (r : L.Hom M) (P : Obj E A L) : v (move e r P) = v P
  lift_eq {A : Rows ι} {L : Layout τ} (P : Obj E A L) (t) : v (P.lift t) = v P + t
  grade {S A B : Rows ι} {L : Layout τ} {p : Mat S A} {i : Mat B S}
    (g : Grade p i) (P : Obj E S L) :
    mass S * v P = mass A * v (proj g.proj P) + mass B * v (ker g P)
  zero (A : Rows ι) (L : Layout τ) : v (0 : Obj E A L) = 0
  atom_eq {A : Rows ι} {L : Layout τ} {x : X A L} (hx : E.Gen x) : v (atom hx) = E.v x
  tail {A B : Rows ι} {L M : Layout τ}
    (P : Obj E A L) {y : X B M} (hy : E.Gen y) :
    v (ten P (Obj.atom hy)) = v P + E.v y

def δ (v : Value E) (P Q : Obj E A L) : ℝ := v (P ⊔ Q) - v P

variable {p : Mat S A} {i : Mat B S} {v : Value E}

namespace Regular
variable (h : Regular v)
include h

lemma gate_eq (g : A.Gate B) (r : L.Hom M) (P : Obj E A L) :
    v (gate g r P) = v P := h.move_eq (.gate g) r P

lemma iso_eq (e : Iso A B) (P : Obj E A L) : v (iso e P) = v P := by
  rw [← move_refl_right, h.move_eq]

lemma sum_eq (b : Bal A B) (P : Obj E A L) (Q : Obj E B L) :
    mass (A.sum B) * v (sum b P Q) = mass A * v P + mass B * v Q := by
  rw [h.grade (.std b), proj_sum, ker_sum]

lemma modular (P Q : Obj E A L) : v (P ⊔ Q) + v (P ⊓ Q) = v P + v Q := by
  apply mul_left_cancel₀ (mass_ne A)
  rw [mul_add, mul_add, ← h.sum_eq .rfl P Q, h.grade (.shear A),
    sup_via_sum, inf_via_sum]

lemma head {x : X A L} (hx : E.Gen x) (Q : Obj E B M) :
    v (ten (atom hx) Q) = E.v x + v Q := by
  rw [← swap_atom, h.gate_eq, h.tail, add_comm]

lemma δ_nonneg (P Q : Obj E A L) : 0 ≤ δ v P Q :=
  sub_nonneg.mpr (h.mono le_sup_left)

lemma le_δ (P Q : Obj E A L) : v Q - v P ≤ δ v P Q :=
  sub_le_sub (h.mono le_sup_right) le_rfl

lemma δ_move (e : Iso A B) (r : L.Hom M) (P Q : Obj E A L) :
    δ v (move e r P) (move e r Q) = δ v P Q := by
  rw [δ, ← move_sup, h.move_eq, h.move_eq, δ]

lemma δ_lift (P Q : Obj E A L) (t) : δ v (P.lift t) (Q.lift t) = δ v P Q := by
  rw [δ, ← lift_sup, h.lift_eq, h.lift_eq, add_sub_add_right_eq_sub, δ]

lemma δ_tail (P Q : Obj E A L) {y : X B M} (hy : E.Gen y) :
    δ v (ten P (atom hy)) (ten Q (atom hy)) = δ v P Q := by
  rw [δ, ← sup_ten_atom, h.tail, h.tail, add_sub_add_right_eq_sub, δ]

lemma δ_grade (g : Grade p i) (P Q : Obj E S L) :
    mass A * δ v (proj g.proj P) (proj g.proj Q) +
    mass B * δ v (ker g P) (ker g Q) ≤ mass S * δ v P Q := by
  simp only [δ, mul_sub, h.grade g, add_sub_add_comm]
  exact add_le_add
    (sub_le_sub (mul_le_mul_of_nonneg_left (h.mono (sup_le
      (proj_mono g.proj le_sup_left) (proj_mono g.proj le_sup_right))) (mass_pos A).le) le_rfl)
    (sub_le_sub (mul_le_mul_of_nonneg_left (h.mono (sup_le
      (ker_mono g le_sup_left) (ker_mono g le_sup_right))) (mass_pos B).le) le_rfl)

lemma δ_proj (gp : Proj p) (P Q : Obj E S L) :
    mass A * δ v (proj gp P) (proj gp Q) ≤ mass S * δ v P Q := by
  obtain ⟨_, _, g⟩ := gp
  exact (le_add_of_nonneg_right
    (mul_nonneg (mass_pos _).le (h.δ_nonneg _ _))).trans (h.δ_grade g P Q)

lemma δ_ker (g : Grade p i) (P Q : Obj E S L) :
    mass B * δ v (ker g P) (ker g Q) ≤ mass S * δ v P Q :=
  (le_add_of_nonneg_left
    (mul_nonneg (mass_pos _).le (h.δ_nonneg _ _))).trans (h.δ_grade g P Q)

lemma δ_sum (b : Bal A B) (P P' : Obj E A L) (Q Q' : Obj E B L) :
    mass (A.sum B) * δ v (sum b P Q) (sum b P' Q') =
      mass A * δ v P P' + mass B * δ v Q Q' := by
  simp only [δ, ← sum_sup, mul_sub, h.sum_eq, add_sub_add_comm]

end Regular

def spin (P : Obj E A L) (v : Value E) : Value E :=
  fun _ _ Q => v (ten P Q) - v P

lemma spin_apply (P : Obj E A L) (v : Value E) (Q : Obj E B M) :
    spin P v Q = v (ten P Q) - v P := rfl

lemma δ_spin (P : Obj E A L) (v : Value E) (Q R : Obj E B M) :
    δ (spin P v) Q R = δ v (ten P Q) (ten P R) := by
  rw [δ, spin_apply, spin_apply, ten_sup, sub_sub_sub_cancel_right, δ]

omit [E.Laws] in
lemma Value.ext {w : Value E} (e : ∀ ⦃A L⦄ (P : Obj E A L), v P = w P) : v = w := by
  funext _ _ P; exact e P

namespace Regular
variable (h : Regular v)
include h

lemma spin_atom {x : X A L} (hx : E.Gen x) : spin (atom hx) v = v := by
  exact Value.ext fun _ _ Q => by rw [spin_apply, h.head, h.atom_eq, add_sub_cancel_left]

lemma spin_spin (P : Obj E A L) (Q : Obj E B M) :
    spin Q (spin P v) = spin (ten P Q) v :=
  Value.ext fun _ _ R => by
    rw [spin_apply, spin_apply, spin_apply, spin_apply, ← ten_assoc, h.gate_eq,
      sub_sub_sub_cancel_right]

lemma grade_left (g : Grade p i) (Z : Rows ι) (R : Obj E (Z.prod S) L) :
    mass S * v R =
      mass A * v (proj (g.prod_left Z).proj R) + mass B * v (ker (g.prod_left Z) R) := by
  apply mul_left_cancel₀ (mass_ne Z)
  simpa only [mass_prod, mul_assoc, mul_add] using h.grade (g.prod_left Z) R

lemma grade_right (g : Grade p i) (Z : Rows ι) (R : Obj E (S.prod Z) L) :
    mass S * v R =
      mass A * v (proj (g.prod_right Z).proj R) + mass B * v (ker (g.prod_right Z) R) := by
  apply mul_left_cancel₀ (mass_ne Z)
  simpa only [mass_prod, mul_assoc, mul_add, mul_left_comm (mass Z)]
    using h.grade (g.prod_right Z) R

lemma regular_spin (P : Obj E C L) : Regular (spin P v) where
  mono k := sub_le_sub (h.mono (ten_mono le_rfl k)) le_rfl
  move_eq e r Q := by rw [spin_apply, ten_move_right, h.move_eq, spin_apply]
  lift_eq Q t := by rw [spin_apply, ten_lift, h.lift_eq, spin_apply, add_sub_right_comm]
  grade g Q := by
    rw [spin_apply, spin_apply, spin_apply, ten_proj, ten_ker, mul_sub, mul_sub, mul_sub,
      h.grade_left g, g.mass_eq, add_mul, add_sub_add_comm]
  zero A L := by
    rw [spin_apply, ← origin, h.tail, ← h.atom_eq (Env.Laws.gen_o A L), origin,
      h.zero, add_zero, sub_self]
  atom_eq hx := by rw [spin_apply, h.tail, add_sub_cancel_left]
  tail Q _ hy := by
    rw [spin_apply, ← ten_assoc, h.gate_eq, h.tail, spin_apply, add_sub_right_comm]

lemma spin_ge (g : Grade p i) (P : Obj E S L) {Q : Obj E C M} (s : Spot Q) :
    mass A * spin (proj g.proj P) v Q + mass B * spin (ker g P) v Q ≤ mass S * spin P v Q := by
  rw [spin_apply, spin_apply, spin_apply, proj_ten_spot _ _ s, mul_sub, mul_sub, mul_sub,
    h.grade g P, h.grade_right g, add_sub_add_comm]
  exact add_le_add le_rfl (sub_le_sub (mul_le_mul_of_nonneg_left
    (h.mono (ker_ten_le g P Q)) (mass_pos B).le) le_rfl)

lemma unique {w : Value E} (k : Regular w)
    (e : ∀ ⦃A L⦄ ⦃P : Obj E A L⦄, Spot P → v P = w P) :
    v = w := by
  refine Value.ext fun A L P => ?_
  obtain ⟨_, b, Y, s, rfl⟩ := P.restrict
  have a := h.grade (.std b) Y
  rw [e s, k.grade (.std b), e (s.project _)] at a
  exact mul_left_cancel₀ (mass_ne A) (add_left_cancel a.symm)

end Regular

omit [E.Laws] in
lemma continuous_value (P : Obj E A L) : Continuous (fun v : Value E => v P) :=
  (continuous_apply P).comp ((continuous_apply L).comp (continuous_apply A))

lemma continuous_δ (P Q : Obj E A L) : Continuous (fun v : Value E => δ v P Q) :=
  (continuous_value _).sub (continuous_value _)

lemma continuous_spin (P : Obj E A L) : Continuous (spin P) :=
  continuous_pi fun _ => continuous_pi fun _ => continuous_pi fun _ =>
    (continuous_value _).sub (continuous_value _)

lemma closed_regular : IsClosed {v : Value E | Regular v} := by
  rw [← closure_subset_iff_isClosed]
  intro v hv
  have eq : ∀ {f g : Value E → ℝ}, Continuous f → Continuous g →
      (∀ w, Regular w → f w = g w) → f v = g v :=
    fun hf hg k => (isClosed_eq hf hg).closure_subset (closure_mono (fun _ => k _) hv)
  exact
    { mono := fun h => (isClosed_le (continuous_value _) (continuous_value _)).closure_subset
        (closure_mono (fun _ k => Regular.mono k h) hv)
      move_eq := fun e r P => eq (continuous_value _) (continuous_value _)
        fun _ k => k.move_eq e r P
      lift_eq := fun P t => eq (continuous_value _) ((continuous_value _).add continuous_const)
        fun _ k => k.lift_eq P t
      grade := fun g P => eq (continuous_const.mul (continuous_value _))
        ((continuous_const.mul (continuous_value _)).add
          (continuous_const.mul (continuous_value _)))
        fun _ k => k.grade g P
      zero := fun A L => eq (continuous_value _) continuous_const fun _ k => k.zero A L
      atom_eq := fun hx => eq (continuous_value _) continuous_const fun _ k => k.atom_eq hx
      tail := fun P _ hy => eq (continuous_value _) ((continuous_value _).add continuous_const)
        fun _ k => k.tail P hy }

end Conjectures.Bsd.BookModel.PP

end
end
end FromC02PPRegular
