import Mathlib
import Conjectures.Bsd.ClosureExportRadcomP07P13Sig

/- Group a WordGrid by flattening each block in the existing list order.
   The validity of the original grid gives the isomorphisms used to
   compare the two choices of permutation arrows. No extra hypothesis
   about the tensor structure or any particular group is required.
   Related definitions and relabeling construction: openai/math,
   revision 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0,
   lean/OAI/NumberTheory/BSD/RADCOM/C11/WordGrid/{Group,Transport}.lean.
   The ordering argument and the proof from the inverse on the flat
   grid are specific to this solution. -/

namespace GroupRows
open Finset
noncomputable section

theorem permute {I J : Type} [Fintype I] [Fintype J] (e : J ≃ I) :
    (univ : Finset I).toList.Perm ((univ : Finset J).toList.map e) := by
  apply (List.perm_ext_iff_of_nodup (nodup_toList _) ((nodup_toList _).map e.injective)).mpr
  intro i
  exact ⟨fun _ => List.mem_map.mpr ⟨e.symm i,by simp,e.apply_symm_apply i⟩,fun _ => by simp⟩

theorem cutperm {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (e : J ⊕ K ≃ I) :
    (univ : Finset I).toList.Perm (((univ : Finset J).toList.map fun j => e (.inl j)) ++
      ((univ : Finset K).toList.map fun k => e (.inr k))) := by
  apply (List.perm_ext_iff_of_nodup (nodup_toList _) ?_).mpr
  · intro i
    refine ⟨fun _ => ?_,fun _ => by simp⟩
    obtain ⟨j|k,rfl⟩ := e.surjective i
    · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨j,by simp,rfl⟩))
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨k,by simp,rfl⟩))
  rw [List.nodup_append]
  refine ⟨(nodup_toList _).map (e.injective.comp Sum.inl_injective),
    (nodup_toList _).map (e.injective.comp Sum.inr_injective),?_⟩
  intro i h k hk ne
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hk
  cases e.injective ne

private theorem align {A : Type} (l r : List A) (hl : l.Nodup) (hr : r.Nodup)
    (allL : ∀ x : A, x ∈ l) (allR : ∀ x : A, x ∈ r) :
    ∃ e : A ≃ A, l.map e = r := by
  classical
  have n : l.length = r.length :=
    ((List.perm_ext_iff_of_nodup hl hr).mpr fun x => iff_of_true (allL x) (allR x)).length_eq
  let left := hl.getEquivOfForallMemList l allL
  let right := hr.getEquivOfForallMemList r allR
  refine ⟨left.symm.trans ((finCongr n).trans right),?_⟩
  apply List.ext_get
  · rwa [List.length_map]
  intro i hi hj
  simp only [List.get_eq_getElem,List.getElem_map]
  let a : Fin l.length := ⟨i,by simpa using hi⟩
  change right (finCongr n (left.symm (left a))) = _
  rw [left.symm_apply_apply]
  rfl

variable (I J : Type) [Fintype I] [Fintype J]

private theorem alignProd : ∃ e : I × J ≃ I × J,
    ((univ : Finset I).toList ×ˢ (univ : Finset J).toList).map e =
      (univ : Finset (I × J)).toList := by
  apply align _ _ ((nodup_toList _).product (nodup_toList _)) (nodup_toList _)
  · rintro ⟨i,j⟩
    simp [List.mem_product]
  intro x
  simp

def flat : I × J ≃ I × J := Classical.choose (alignProd I J)

theorem flat_eq :
    ((univ : Finset I).toList.flatMap fun i =>
      (univ : Finset J).toList.map fun j => flat I J (i,j)) =
      (univ : Finset (I × J)).toList := by
  have h : ((univ : Finset I).toList.flatMap fun i =>
    (univ : Finset J).toList.map fun j => (i,j)).map (flat I J) =
      (univ : Finset (I × J)).toList := Classical.choose_spec (alignProd I J)
  simpa only [List.map_flatMap,List.map_map,Function.comp_def] using h

end
end GroupRows

namespace GroupRows
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet} [C.Tensor] {ι κ : Type}

lemma routeTyped {X : ι → C.Ob} {l k : List ι} {f : C.Arr} (h : Route X l k f) :
    Arr.On f (l.ten X) (k.ten X) := by
  induction h with
  | id l => exact ⟨rfl,rfl⟩
  | swap l k =>
    rw [List.ten_append,List.ten_append]
    exact Tensor.braid_on _ _
  | mul _ _ u v =>
    constructor
    · rw [Tensor.src_mul, u.src, v.src, List.ten_append]
    · rw [Tensor.tgt_mul, u.tgt, v.tgt, List.ten_append]
  | comp _ _ u v => exact ⟨v.src,u.tgt⟩

private lemma routeExists (X : ι → C.Ob) {l k : List ι} (p : l.Perm k) :
    ∃ f : C.Arr, Route X l k f := by
  induction p with
  | nil => exact ⟨_,.id []⟩
  | cons i _ ih =>
    obtain ⟨f,hf⟩ := ih
    exact ⟨_,Route.mul (Route.id (X:=X) [i]) hf⟩
  | swap i j l =>
    exact ⟨_,Route.mul (Route.swap (X:=X) [j] [i]) (Route.id (X:=X) l)⟩
  | trans _ _ a b =>
    obtain ⟨f,hf⟩ := a
    obtain ⟨g,hg⟩ := b
    exact ⟨_,Route.comp hg hf⟩

lemma canRoute (X : ι → C.Ob) {l k : List ι} (p : l.Perm k) :
    ∃ f, Arr.On f (l.ten X) (k.ten X) ∧ Route X l k f := by
  obtain ⟨f,hf⟩ := routeExists X p
  exact ⟨f,routeTyped hf,hf⟩

lemma expand (Y : κ → C.Ob) (b : ι → List κ) {l k : List ι} {f : C.Arr}
    (h : Route (fun i => (b i).ten Y) l k f) :
    Route Y (l.flatMap b) (k.flatMap b) f := by
  induction h with
  | id l => simpa only [List.ten_flatMap] using Route.id (X:=Y) (l.flatMap b)
  | swap l k =>
    rw [List.flatMap_append,List.flatMap_append]
    simpa only [List.ten_flatMap] using Route.swap (X:=Y) (l.flatMap b) (k.flatMap b)
  | mul _ _ u v =>
    rw [List.flatMap_append,List.flatMap_append]
    exact .mul u v
  | comp _ _ u v => exact .comp u v

end GroupRows

namespace GroupRows
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {X Y : C.Ob} {Q P : C.Arr → Prop}

lemma sameArrow {a b : C.Arr} (ha : Arr.On a X Y) (hb : Arr.On b X Y)
    (eq : ∀ x : C.El, a.run x = b.run x) : a = b := by
  have es := ha.src.trans hb.src.symm
  have et := ha.tgt.trans hb.tgt.symm
  have ef := AddMonoidHom.ext eq
  cases a
  cases b
  cases es
  cases et
  cases ef
  rfl

lemma zeroInvTarget (hi : (X.zero Y).inv.Iso) {y : C.El} (hy : y ∈ C.fiber Y) :
    y = 0 := by
  classical
  by_cases ex : ∃! f, Arr.On f Y X ∧ (X.zero Y).comp f = Y.id
  · obtain ⟨f,_,e⟩ := ex.exists
    have hz : (0 : C.El) = C.pr Y y := congrArg (fun t : C.Arr => t.run y) e
    exact (C.pr_self Y hy).symm.trans hz.symm
  · have hv : (X.zero Y).inv = Y.zero X := by
      change Arr.pick Y X (fun f => (X.zero Y).comp f = Y.id) = _
      unfold Arr.pick
      rw [dite_eq_right ex]
    rw [hv] at hi
    have ker : (Y.zero X).ker = ⊥ := hi.1
    have mem : y ∈ (Y.zero X).ker.sg := ⟨hy,AddSubgroup.zero_mem (⊥ : AddSubgroup C.El)⟩
    rw [ker] at mem
    exact AddSubgroup.mem_bot.mp mem

variable [C.Tensor]

lemma samePick (ex : ∃ f, Arr.On f X Y ∧ Q f) (sub : ∀ f, Q f → P f)
    (hi : (Arr.pick X Y P).inv.Iso) : Arr.pick X Y Q = Arr.pick X Y P := by
  classical
  by_cases hp : ∃! f, Arr.On f X Y ∧ P f
  · obtain ⟨f,hf,qf⟩ := ex
    have hq : ∃! f, Arr.On f X Y ∧ Q f :=
      ⟨f,⟨hf,qf⟩,fun g h => hp.unique ⟨h.1,sub g h.2⟩ ⟨hf,sub f qf⟩⟩
    exact hp.unique ⟨Arr.pick_on ..,sub _ (Arr.pick_spec hq)⟩ ⟨Arr.pick_on ..,Arr.pick_spec hp⟩
  · have hz : Arr.pick X Y P = X.zero Y := by
      unfold Arr.pick
      rw [dite_eq_right hp]
    rw [hz] at hi ⊢
    apply sameArrow (Arr.pick_on X Y Q) ⟨rfl,rfl⟩
    intro x
    apply zeroInvTarget hi
    have ht := C.tgt_rule (Arr.pick X Y Q).good x
    rwa [(Arr.pick_on X Y Q).tgt] at ht

lemma idInv (X : C.Ob) : X.id.inv = X.id := by
  have left (f : C.Arr) (hf : Arr.On f X X) : X.id.comp f = f := by
    refine sameArrow ⟨hf.src,rfl⟩ hf ?_
    intro x
    have h := C.tgt_rule f.good x
    rw [hf.tgt] at h
    exact C.pr_self X h
  have h : ∃! f, Arr.On f X X ∧ X.id.comp f = X.id :=
    ⟨X.id,⟨⟨rfl,rfl⟩,left _ ⟨rfl,rfl⟩⟩, fun f hf => (left f hf.1).symm.trans hf.2⟩
  change Arr.pick X X (fun f => X.id.comp f = X.id) = X.id
  exact h.unique ⟨Arr.pick_on .., Arr.pick_spec h⟩ ⟨⟨rfl,rfl⟩,left _ ⟨rfl,rfl⟩⟩

end GroupRows

namespace GroupRows
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Finset

noncomputable def block (I J : Type) [Fintype I] [Fintype J] (i : I) :=
  (univ : Finset J).toList.map fun j => flat I J (i,j)

variable {C : Sheet} [C.Tensor]

private lemma ten_block (W : C.Ob) (I J : Type) [Fintype I] [Fintype J] :
    (fun i : I => (block I J i).ten (fun _ : I × J => W)) = (fun _ : I => W.word J) := by
  funext i
  rw [block,List.ten_map]
  rfl

lemma word_eq (W : C.Ob) (I J : Type) [Fintype I] [Fintype J] :
    W.word (I × J) = (W.word J).word I := by
  change (univ : Finset (I × J)).toList.ten (fun _ => W) =
    (univ : Finset I).toList.ten (fun _ => W.word J)
  have eq : (univ : Finset I).toList.flatMap (block I J) =
      (univ : Finset (I × J)).toList := flat_eq I J
  rw [← eq,List.ten_flatMap,ten_block W I J]

private lemma expand_pick {I J : Type} (Y : J → C.Ob) (b : I → List J)
    {s l : List I} (p : s.Perm l)
    (iso : (weave Y (s.flatMap b) (l.flatMap b)).inv.Iso) :
    weave (fun i => (b i).ten Y) s l = weave Y (s.flatMap b) (l.flatMap b) := by
  unfold weave at iso ⊢
  rw [List.ten_flatMap,List.ten_flatMap] at iso ⊢
  exact samePick (canRoute (fun i => (b i).ten Y) p) (fun _ h => expand Y b h) iso

lemma weave_eq (W : C.Ob) {I J : Type} [Fintype I] [Fintype J]
    (l : List I) (k : List (I × J)) (p : (univ : Finset I).toList.Perm l)
    (eq : l.flatMap (block I J) = k) (iso : (weave (fun _ : I × J => W) univ.toList k).inv.Iso) :
    weave (fun _ : I => W.word J) univ.toList l =
      weave (fun _ : I × J => W) univ.toList k := by
  have first : (univ : Finset I).toList.flatMap (block I J) =
      (univ : Finset (I × J)).toList := flat_eq I J
  rw [← first,← eq] at iso ⊢
  rw [← ten_block W I J]
  exact expand_pick (fun _ : I × J => W) (block I J) p iso

end GroupRows

/- Based on the relabel construction in OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Transport
   (Apache-2.0). This version uses arbitrary additive groups and transports along object equalities. -/
noncomputable section
namespace GroupRows

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC10C13c

variable {C : Sheet} [C.Linear KB] {Γ : Type} [AddCommGroup Γ]
  {X Y : C.Ob} {I L J M : Type}

def pullKB {A B : Type} (d : A → B) : (B → KB) →ₐ[KB] (A → KB) where
  toFun u a := u (d a)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def castGrid (g : Grid X I L Γ) (h : X = Y) (e : J ≃ I) (b : L ≃ M) : Grid Y J M Γ := by
  subst Y
  let d : GridBase Γ I L → GridBase Γ J M := fun w => (b w.1,fun j => w.2 (e j))
  let r : (J → Γ) → I → Γ := fun a i => a (e.symm i)
  refine ⟨g.B.comp (pullKB d),fun a => g.σ (r a),g.σ_zero,fun a z => g.σ_add (r a) (r z),?_⟩
  intro a u
  have shift (w : GridBase Γ I L) :
      d (w.1,w.2 - r a) = ((d w).1,(d w).2 - a) := by
    refine Prod.ext rfl ?_
    funext j
    simp [d,r]
  change g.σ (r a) * g.B (fun w => u (d w)) =
    g.B (fun w => u ((d w).1,(d w).2 - a)) * g.σ (r a)
  rw [g.σ_mul_B]
  simp only [shift]

lemma cast_σ (g : Grid X I L Γ) (h : X = Y) (e : J ≃ I) (b : L ≃ M) (a : J → Γ) :
    ((castGrid g h e b).σ a).arr = (g.σ (fun i => a (e.symm i))).arr := by
  subst Y
  rfl

lemma cast_B (g : Grid X I L Γ) (h : X = Y) (e : J ≃ I) (b : L ≃ M)
    (u : GridBase Γ J M → KB) :
    ((castGrid g h e b).B u).arr = (g.B (fun w => u (b w.1,fun i => w.2 (e i)))).arr := by
  subst Y
  rfl

lemma cast_reindex {p : Grid X I L Γ} {q : Grid Y J M Γ}
    {e : J ≃ I} {b : L ≃ M} {f : C.Arr}
    {X' Y' : C.Ob} {I' L' J' M' : Type} {e' : J' ≃ I'} {b' : L' ≃ M'}
    (h : p.Reindex q e b f)
    (hp : X = X') (ep : I' ≃ I) (bp : L ≃ L')
    (hq : Y = Y') (eq : J' ≃ J) (bq : M ≃ M')
    (ce : ∀ i, e (eq i) = ep (e' i)) (cb : ∀ l, bq (b l) = b' (bp l)) :
    (castGrid p hp ep bp).Reindex (castGrid q hq eq bq) e' b' f := by
  refine ⟨⟨h.on.src.trans hq,h.on.tgt.trans hp⟩,h.iso,?_,?_⟩
  · intro a
    have align (j : J) : ep.symm (e j) = e' (eq.symm j) := by
      apply ep.injective
      rw [Equiv.apply_symm_apply,← ce,Equiv.apply_symm_apply]
    rw [cast_σ,cast_σ,h.σ]
    simp only [align]
  · intro u
    rw [cast_B,cast_B]
    have hu := h.B (fun w => u (bq w.1,fun j => w.2 (eq j)))
    simpa only [ce,cb] using hu

end GroupRows
end

namespace GroupRows
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC10C13c

variable {C : Sheet} [C.Linear KB] [C.Tensor] {Γ : Type} [AddCommGroup Γ]
variable {X X₁ X₂ Y Y₁ Y₂ : C.Ob}
variable {I I₁ I₂ J J₁ J₂ L L₁ L₂ M M₁ M₂ : Type}

lemma cast_prod {p : Grid X I L Γ} {q : Grid X₁ I₁ L₁ Γ} {r : Grid X₂ I₂ L₂ Γ}
    {e : I₁ ⊕ I₂ ≃ I} {b : L ≃ L₁ × L₂} {f : C.Arr} (h : p.IsProd q r e b f)
    (hp : X = Y) (ep : J ≃ I) (bp : L ≃ M)
    (hq : X₁ = Y₁) (eq : J₁ ≃ I₁) (bq : L₁ ≃ M₁)
    (hr : X₂ = Y₂) (er : J₂ ≃ I₂) (br : L₂ ≃ M₂)
    {e' : J₁ ⊕ J₂ ≃ J} {b' : M ≃ M₁ × M₂}
    (cl : ∀ i, e (.inl (eq i)) = ep (e' (.inl i)))
    (cr : ∀ i, e (.inr (er i)) = ep (e' (.inr i)))
    (ll : ∀ l, bq (b l).1 = (b' (bp l)).1)
    (lr : ∀ l, br (b l).2 = (b' (bp l)).2) :
    (castGrid p hp ep bp).IsProd (castGrid q hq eq bq) (castGrid r hr er br) e' b' f := by
  refine ⟨?_,h.iso,?_,?_⟩
  · rw [← hp,← hq,← hr]
    exact h.on
  · intro a
    have left (i : I₁) : ep.symm (e (.inl i)) = e' (.inl (eq.symm i)) := by
      apply ep.injective
      rw [ep.apply_symm_apply, ← cl, eq.apply_symm_apply]
    have right (i : I₂) : ep.symm (e (.inr i)) = e' (.inr (er.symm i)) := by
      apply ep.injective
      rw [ep.apply_symm_apply, ← cr, er.apply_symm_apply]
    rw [cast_σ, cast_σ, cast_σ, h.σ]
    simp only [left,right]
  · intro u v
    rw [cast_B, cast_B, cast_B, ← h.B]
    simp only [cl,cr,ll,lr]

end GroupRows

noncomputable section
namespace GroupRows
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Finset
open Conjectures.Bsd.SeedC10C13c Word
variable {C : Sheet} [C.Tensor] {I J K L : Type}
  [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def link (J : Type) [Fintype J] (e : K ≃ I) : K × J ≃ I × J :=
  ((flat K J).symm.trans (renameCoord e J)).trans (flat I J)

def cut (J : Type) [Fintype J] (e : K ⊕ L ≃ I) : (K × J) ⊕ (L × J) ≃ I × J :=
  ((Equiv.sumCongr (flat K J).symm (flat L J).symm).trans (splitCoord e J)).trans (flat I J)

def oneLink (J : Type) [Fintype J] : J ≃ Unit × J :=
  (unaryCoord J).trans (flat Unit J)

lemma alignMap (f : K → I) (r : K × J → I × J)
    (hr : ∀ k j, r (flat K J (k,j)) = flat I J (f k,j)) :
    ((univ : Finset K).toList.map f).flatMap (block I J) =
      (univ : Finset (K × J)).toList.map r := by
  rw [← flat_eq K J,List.map_flatMap,List.flatMap_map]
  simp only [Function.comp_def,List.map_map,block,hr]

lemma renameEq (W : C.Ob) (e : K ≃ I)
    (iso : (W.wordRename (link J e)).inv.Iso) :
    (W.word J).wordRename e = W.wordRename (link J e) := by
  refine weave_eq W _ _ (permute e) (alignMap e (link J e) ?_) iso
  intro k j
  simp only [link, Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

lemma splitEq (W : C.Ob) (e : K ⊕ L ≃ I)
    (iso : (W.wordSplit (cut J e)).inv.Iso) :
    (W.word J).wordSplit e = W.wordSplit (cut J e) := by
  refine weave_eq W _ _ (cutperm e) ?_ iso
  rw [List.flatMap_append]
  congr 1
  · apply alignMap
    intro k j
    simp only [cut,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Equiv.symm_apply_apply]
    rfl
  · apply alignMap
    intro l j
    simp only [cut,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,Equiv.symm_apply_apply]
    rfl

lemma unaryEq (W : C.Ob) (iso : (W.wordRename (oneLink J)).inv.Iso) :
    (W.wordRename (oneLink J)).inv = (W.word J).id := by
  let s := (univ : Finset (Unit × J)).toList
  let Y : Unit × J → C.Ob := fun _ => W
  have h : (univ : Finset J).toList.map (oneLink J) = s := by
    have t := flat_eq Unit J
    rw [show (univ : Finset Unit) = {()} by simp,Finset.toList_singleton,List.flatMap_singleton] at t
    exact t
  change (weave Y s ((univ : Finset J).toList.map (oneLink J))).inv.Iso at iso
  change (weave Y s ((univ : Finset J).toList.map (oneLink J))).inv = _
  rw [h] at iso ⊢
  let X := s.ten Y
  have mx : X = W.word J := (word_eq W Unit J).trans (W.word J).word_unary
  have one : ∃! f : C.Arr, Arr.On f X X ∧ f = X.id :=
    ⟨X.id,⟨⟨rfl,rfl⟩,rfl⟩,fun _ m => m.2⟩
  have eq : X.id = weave Y s s :=
    (Arr.pick_spec one).symm.trans
      (samePick one.exists (fun _ hr => hr.symm ▸ Route.id s) iso)
  rw [← eq,idInv,mx]

end GroupRows
end

noncomputable section
namespace GroupRows
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Finset
open Conjectures.Bsd.SeedC10C13c Word
variable {C : Sheet} [C.Linear KB] [C.Tensor] {Γ : Type} [AddCommGroup Γ]
variable {W : C.Ob} {α Λ : Type}
def addr (I J α : Type) [Fintype I] [Fintype J] : I × (J × α) ≃ (I × J) × α :=
  (Equiv.prodAssoc I J α).symm.trans (renameCoord (flat I J) α)

def names (I J Λ : Type) [Fintype I] [Fintype J] : (I × J → Λ) ≃ (I → J → Λ) :=
  (renameLabel (flat I J) Λ).trans (Equiv.curry I J Λ)

def grouped (g : WordGrid W α Λ Γ) (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    WordGrid (W.word J) (J × α) (J → Λ) Γ where
  letter := g.word J
  word I _ _ _ := castGrid (g.word (I × J)) (word_eq W I J) (addr I J α) (names I J Λ)

lemma grouped_valid (g : WordGrid W α Λ Γ) (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (hg : g.Valid) : (grouped g J).Valid := by
  constructor
  · have h := hg.rename (oneLink J)
    rw [unaryEq W h.iso] at h
    change (castGrid _ _ _ _).Reindex (g.word J) _ _ _
    exact cast_reindex h (word_eq W Unit J) (addr Unit J α) (names Unit J Λ)
      rfl (.refl _) (.refl _) (fun _ => rfl) (fun _ => rfl)
  · intro I K _ _ _ _ _ _ e
    have h := hg.rename (link J e)
    rw [← renameEq W e h.iso] at h
    refine cast_reindex h (word_eq W I J) (addr I J α) (names I J Λ)
      (word_eq W K J) (addr K J α) (names K J Λ) ?_ ?_
    · rintro ⟨i,j,a⟩
      exact congrArg (fun p => (flat I J (renameCoord e J p), a))
        ((flat K J).symm_apply_apply (i,j))
    · intro l
      funext k j
      exact congrArg (fun p => l (flat I J (renameCoord e J p)))
        ((flat K J).symm_apply_apply (k,j))
  · intro I K L _ _ _ _ _ _ _ _ _ e
    have h := hg.split (cut J e)
    rw [← splitEq W e h.iso] at h
    refine cast_prod h (word_eq W I J) (addr I J α) (names I J Λ)
      (word_eq W K J) (addr K J α) (names K J Λ)
      (word_eq W L J) (addr L J α) (names L J Λ) ?_ ?_ ?_ ?_
    · rintro ⟨i,j,a⟩
      exact congrArg (fun p => (flat I J (splitCoord e J (.inl p)),a))
        ((flat K J).symm_apply_apply (i,j))
    · rintro ⟨i,j,a⟩
      exact congrArg (fun p => (flat I J (splitCoord e J (.inr p)),a))
        ((flat L J).symm_apply_apply (i,j))
    · intro l
      funext k j
      exact congrArg (fun p => l (flat I J (splitCoord e J (.inl p))))
        ((flat K J).symm_apply_apply (k,j))
    · intro l
      funext k j
      exact congrArg (fun p => l (flat I J (splitCoord e J (.inr p))))
        ((flat L J).symm_apply_apply (k,j))

end GroupRows
end

theorem Conjectures.Bsd.ClosureP09WordgridGroupService : (∀ (C : Conjectures.Bsd.SeedC03.Sheet) [C.Linear Conjectures.Bsd.SeedC03.KB] [C.Tensor] (Γ : Type) [AddCommGroup Γ], Nonempty (Conjectures.Bsd.P07P13Sig.WordGridGroupService C Γ)) := by
  intro C _ _ Γ _
  exact ⟨{ group := GroupRows.grouped
           group_letter := fun _ _ => rfl
           valid_group := GroupRows.grouped_valid }⟩
