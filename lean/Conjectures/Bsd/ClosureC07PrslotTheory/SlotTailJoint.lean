import Conjectures.Bsd.ClosureC07PrslotTheory.SharpFlow
import Conjectures.Bsd.ClosureC07PrslotTheory.EngineInst

/-!
Finite stack helpers, box period extensions, radial tail/joint lemmas, and
period local epimorphisms for `Conjectures.Bsd.ClosureC07PrslotTheory`.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
Cat/Stack/{Basic,Map,Length}, C03/Stack/Total, C04/Slot/{BoxBasic,BoxPartition,DepthBasic,Tail,Joint,Period,PeriodGeneric}.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureC07PrslotTheoryAux

open Filter Topology Real Set
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07

/-! ### Finite sum and stack helpers -/

section StackHelpers
variable {C : Sheet} {ι κ : Type*}

private noncomputable def isoInv {f : C.Arr} (hi : f.Iso) : C.Arr :=
  (outOf_exists hi.2 (by rw [Ob.src_id]) (by rw [hi.1.ker, Ob.ker_id])).choose

private lemma isoInv_on {f : C.Arr} (hi : f.Iso) : Arr.On (isoInv hi) f.tgt f.src :=
  let h := (outOf_exists hi.2 (by rw [Ob.src_id]) (by rw [hi.1.ker, Ob.ker_id])).choose_spec.1
  ⟨h.src, h.tgt.trans (Ob.tgt_id f.src)⟩

private lemma isoInv_comp {f : C.Arr} (hi : f.Iso) : Arr.comp (isoInv hi) f = f.src.id :=
  (outOf_exists hi.2 (by rw [Ob.src_id]) (by rw [hi.1.ker, Ob.ker_id])).choose_spec.2.1

private lemma comp_isoInv {f : C.Arr} (hi : f.Iso) : Arr.comp f (isoInv hi) = f.tgt.id := by
  apply hi.2.cancel (by rw [Arr.src_comp, (isoInv_on hi).src]) (by rw [Ob.src_id])
  rw [Arr.comp_assoc, isoInv_comp hi, Arr.comp_id rfl, Arr.id_comp rfl]

private lemma isoInv_epi {f : C.Arr} (hi : f.Iso) : (isoInv hi).Epi :=
  epi_of_right_inv (g := f) (by rw [isoInv_comp hi, (isoInv_on hi).tgt])

private lemma ob_sum_apply' (X Y : C.Ob) (s : Finset ι) (f : ι → C.Arr) (x : C.El) :
    X.sum Y s f x = ∑ i ∈ s, Y.id (f i (X.id x)) := by
  change (∑ i ∈ s, (Arr.comp Y.id (Arr.comp (f i) X.id)).run) x = _
  rw [AddMonoidHom.finsetSum_apply]; rfl

private lemma ob_sumAll_apply' [Fintype ι] (X Y : C.Ob) (f : ι → C.Arr) (x : C.El) :
    X.sumAll Y f x = ∑ i, Y.id (f i (X.id x)) := by
  unfold Ob.sumAll
  rw [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι)]
  exact ob_sum_apply' X Y Finset.univ f x

private lemma ob_sumAll_congr [Finite ι] (X Y : C.Ob) {f g : ι → C.Arr} (h : ∀ i, f i = g i) :
    X.sumAll Y f = X.sumAll Y g := by rw [funext h]

private lemma ob_comp_sumAll [Finite ι] (X : C.Ob) {Y Z : C.Ob} {a : C.Arr}
    (ha : Arr.On a Y Z) (f : ι → C.Arr) :
    Arr.comp a (X.sumAll Y f) = X.sumAll Z fun i => Arr.comp a (f i) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine Arr.ext rfl ha.tgt fun x => ?_
  rw [Arr.comp_apply, ob_sumAll_apply', map_sum, ob_sumAll_apply']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Arr.apply_id ha.src, Arr.comp_apply, Ob.id_apply (ha.apply_mem _)]

private lemma ob_sumAll_comp [Finite ι] {X Y : C.Ob} (Z : C.Ob) {a : C.Arr}
    (ha : Arr.On a X Y) (f : ι → C.Arr) (hf : ∀ i, (f i).tgt = Z) :
    Arr.comp (Y.sumAll Z f) a = X.sumAll Z fun i => Arr.comp (f i) a := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine Arr.ext ha.src rfl fun x => ?_
  rw [Arr.comp_apply, ob_sumAll_apply', ob_sumAll_apply']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show Y.id (a x) = a x from Ob.id_apply (ha.apply_mem x),
    Arr.comp_apply, Arr.apply_id ha.src]

def stackPack [Finite ι] (s : C.Stack ι) (x : ι → C.El) : C.El :=
  let _ : Fintype ι := Fintype.ofFinite ι
  ∑ i, s.inc i (x i)

lemma stack_pack_eq [Fintype ι] (s : C.Stack ι) (x : ι → C.El) :
    stackPack s x = ∑ i, s.inc i (x i) := by
  unfold stackPack
  exact congrArg (fun inst : Fintype ι => @Finset.sum ι C.El _ (@Finset.univ ι inst) (fun i => s.inc i (x i)))
    (Subsingleton.elim _ _)

lemma stack_pack_mem [Finite ι] (s : C.Stack ι) (x : ι → C.El) :
    stackPack s x ∈ s.total.full := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [stack_pack_eq]
  exact s.total.full.sum_mem fun i _ => (s.inc_on i).apply_mem (x i)

lemma stack_pr_inc_same [Finite ι] (s : C.Stack ι) (i : ι) (x : C.El) :
    s.pr i (s.inc i x) = (s.part i).id x :=
  Arr.congr_apply (s.pr_inc i) x

lemma stack_pr_inc_ne [Finite ι] (s : C.Stack ι) {i j : ι} (h : i ≠ j) (x : C.El) :
    s.pr i (s.inc j x) = 0 := by
  have := Arr.congr_apply (s.pr_inc_ne h) x
  simpa only [Arr.comp_apply, Ob.zero_apply] using this

lemma stack_pr_pack [Finite ι] (s : C.Stack ι) (i : ι) (x : ι → C.El) :
    s.pr i (stackPack s x) = (s.part i).id (x i) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [stack_pack_eq, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
    stack_pr_inc_same]
  intro j _ h
  exact stack_pr_inc_ne s h.symm (x j)

lemma stack_pack_pr_of_mem [Finite ι] (s : C.Stack ι) {x : C.El} (hx : x ∈ s.total.full) :
    stackPack s (fun i => s.pr i x) = x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [stack_pack_eq, s.sum_inc_pr_apply, Ob.id_apply hx]

lemma stack_el_ext [Finite ι] (s : C.Stack ι) {x y : C.El}
    (hx : x ∈ s.total.full) (hy : y ∈ s.total.full)
    (eq : ∀ i, s.pr i x = s.pr i y) : x = y := by
  rw [← stack_pack_pr_of_mem s hx, ← stack_pack_pr_of_mem s hy, funext eq]

lemma stack_pack_zero [Finite ι] (s : C.Stack ι) : stackPack s (fun _ => 0) = 0 :=
  stack_el_ext s (stack_pack_mem s _) s.total.full.zero_mem fun i => by
    rw [stack_pr_pack, map_zero, map_zero]

lemma stack_lift_on [Finite ι] (s : C.Stack ι) (X : C.Ob) (f : ι → C.Arr) :
    Arr.On (s.lift X f) X s.total := ⟨rfl, rfl⟩

lemma stack_diag_on [Finite ι] (s t : C.Stack ι) (f : ι → C.Arr) :
    Arr.On (s.diag t f) s.total t.total := ⟨rfl, rfl⟩

lemma stack_lift_apply' [Finite ι] (s : C.Stack ι) (X : C.Ob) (f : ι → C.Arr) (x : C.El) :
    s.lift X f x = stackPack s fun i => f i (X.id x) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [stack_pack_eq]
  unfold Stack.lift
  rw [ob_sumAll_apply']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Ob.id_apply (by rw [← (s.inc_on i).tgt]; exact (s.inc i).apply_mem _), Arr.comp_apply]

lemma stack_diag_apply [Finite ι] (s t : C.Stack ι) (f : ι → C.Arr) (x : C.El) :
    s.diag t f x = stackPack t fun i => f i (s.pr i x) := by
  change t.lift s.total (fun i => Arr.comp (f i) (s.pr i)) x = _
  rw [stack_lift_apply']
  exact congrArg (stackPack t) (funext fun i => by rw [Arr.comp_apply, Arr.apply_id (s.pr_on i).src])

lemma stack_pr_lift [Finite ι] (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, Arr.On (f i) X (s.part i)) (i : ι) :
    Arr.comp (s.pr i) (s.lift X f) = f i := by
  refine Arr.ext (hf i).src.symm (by rw [Arr.tgt_comp, (s.pr_on i).tgt, (hf i).tgt]) fun x => ?_
  rw [Arr.comp_apply, stack_lift_apply', stack_pr_pack,
    Ob.id_apply (by rw [← (hf i).tgt]; exact (f i).apply_mem _), Arr.apply_id (hf i).src]

lemma stack_pr_lift_apply [Finite ι] (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, Arr.On (f i) X (s.part i)) (i : ι) (x : C.El) :
    s.pr i (s.lift X f x) = f i x :=
  Arr.congr_apply (stack_pr_lift s hf i) x

lemma stack_lift_comp [Finite ι] (s : C.Stack ι) {X Y : C.Ob} {a : C.Arr}
    (ha : Arr.On a Y X) (f : ι → C.Arr) :
    Arr.comp (s.lift X f) a = s.lift Y fun i => Arr.comp (f i) a := by
  unfold Stack.lift
  rw [ob_sumAll_comp _ ha _ (fun i => by rw [Arr.tgt_comp, (s.inc_on i).tgt])]
  exact ob_sumAll_congr _ _ fun i => Arr.comp_assoc _ _ _

lemma stack_diag_inc [Finite ι] (s t : C.Stack ι) {f : ι → C.Arr}
    (hf : ∀ i, Arr.On (f i) (s.part i) (t.part i)) (i : ι) :
    Arr.comp (s.diag t f) (s.inc i) = Arr.comp (t.inc i) (f i) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine Arr.ext (by rw [Arr.src_comp, (s.inc_on i).src, Arr.src_comp, (hf i).src])
    (by rw [Arr.tgt_comp, (stack_diag_on s t f).tgt, Arr.tgt_comp, (t.inc_on i).tgt]) fun x => ?_
  rw [Arr.comp_apply, stack_diag_apply, stack_pack_eq,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i), stack_pr_inc_same,
    Arr.apply_id (hf i).src, Arr.comp_apply]
  intro j _ h
  rw [stack_pr_inc_ne s h, map_zero, map_zero]

lemma stack_diag_lift [Finite ι] (s t : C.Stack ι) {f : ι → C.Arr}
    (hf : ∀ i, Arr.On (f i) (s.part i) (t.part i)) (X : C.Ob) (g : ι → C.Arr) :
    Arr.comp (s.diag t f) (s.lift X g) = t.lift X fun i => Arr.comp (f i) (g i) := by
  unfold Stack.lift
  rw [ob_comp_sumAll _ (stack_diag_on s t f)]
  exact ob_sumAll_congr _ _ fun i => by dsimp only; rw [← Arr.comp_assoc, stack_diag_inc s t hf, Arr.comp_assoc]

lemma stack_diag_comp_diag [Finite ι] (s t u : C.Stack ι) {f g : ι → C.Arr}
    (hf : ∀ i, Arr.On (f i) (s.part i) (t.part i))
    (hg : ∀ i, Arr.On (g i) (t.part i) (u.part i)) :
    Arr.comp (t.diag u g) (s.diag t f) = s.diag u fun i => Arr.comp (g i) (f i) := by
  change Arr.comp (t.diag u g) (t.lift s.total fun i => Arr.comp (f i) (s.pr i)) = _
  rw [stack_diag_lift t u hg]
  exact ob_sumAll_congr _ _ fun i => by dsimp only; rw [Arr.comp_assoc, Arr.comp_assoc]

lemma stack_diag_id [Finite ι] (s : C.Stack ι) :
    s.diag s (fun i => (s.part i).id) = s.total.id :=
  Arr.ext rfl rfl fun x => by
    rw [stack_diag_apply]
    have : (fun i => (s.part i).id (s.pr i x)) = fun i => s.pr i x :=
      funext fun i => Ob.id_apply (by rw [← (s.pr_on i).tgt]; exact (s.pr i).apply_mem x)
    rw [this]
    let _ : Fintype ι := Fintype.ofFinite ι
    rw [stack_pack_eq, s.sum_inc_pr_apply]

lemma stack_iso_diag [Finite ι] (s t : C.Stack ι) {f : ι → C.Arr}
    (hf : ∀ i, Arr.On (f i) (s.part i) (t.part i)) (hi : ∀ i, (f i).Iso) :
    (s.diag t f).Iso := by
  have hg (i : ι) : Arr.On (isoInv (hi i)) (t.part i) (s.part i) := by
    have h1 := isoInv_on (hi i)
    rwa [(hf i).src, (hf i).tgt] at h1
  refine ⟨mono_of_left_inv (g := t.diag s fun i => isoInv (hi i)) ?_,
    epi_of_right_inv (g := t.diag s fun i => isoInv (hi i)) ?_⟩
  · rw [stack_diag_comp_diag s t s hf hg]
    have e : (fun i => Arr.comp (isoInv (hi i)) (f i)) = fun i => (s.part i).id :=
      funext fun i => by rw [isoInv_comp (hi i), (hf i).src]
    rw [e, stack_diag_id, (stack_diag_on s t f).src]
  · rw [stack_diag_comp_diag t s t hg hf]
    have e : (fun i => Arr.comp (f i) (isoInv (hi i))) = fun i => (t.part i).id :=
      funext fun i => by rw [comp_isoInv (hi i), (hf i).tgt]
    rw [e, stack_diag_id, (stack_diag_on s t f).tgt]

lemma stack_epi_pr [Finite ι] (s : C.Stack ι) (i : ι) : (s.pr i).Epi :=
  epi_of_right_inv (g := s.inc i) (by rw [s.pr_inc, (s.pr_on i).tgt])

lemma stack_epi_lift_iff [Finite ι] (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, Arr.On (f i) X (s.part i)) :
    (s.lift X f).Epi ↔
      ∀ y : ι → C.El, (∀ i, y i ∈ (s.part i).full) → ∃ x ∈ X.full, ∀ i, f i x = y i := by
  constructor
  · intro h y hy
    have hmem : stackPack s y ∈ (s.lift X f).im := by
      rw [h.im]; exact stack_pack_mem s y
    obtain ⟨x, hx, e⟩ := Arr.mem_im.mp hmem
    exact ⟨x, hx, fun i => by
      rw [← stack_pr_lift_apply s hf, e, stack_pr_pack, Ob.id_apply (hy i)]⟩
  · intro h
    refine Arr.epi_iff.mpr fun y hy => ?_
    obtain ⟨x, hx, e⟩ := h (fun i => s.pr i y) fun i => (s.pr_on i).apply_mem y
    refine ⟨x, hx, stack_el_ext s ((stack_lift_on s X f).apply_mem x) hy fun i => ?_⟩
    rw [stack_pr_lift_apply s hf, e]

lemma stack_ker_lift_iff [Finite ι] (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, Arr.On (f i) X (s.part i)) {U : C.Cut} :
    U ≤ (s.lift X f).ker ↔ U ≤ X.full ∧ ∀ i, U ≤ (f i).ker := by
  constructor
  · intro h
    refine ⟨h.trans (s.lift X f).ker_le_full, fun i => ?_⟩
    rw [← stack_pr_lift s hf i]
    exact h.trans (Arr.ker_le_ker_comp ..)
  · rintro ⟨h, h'⟩ x hx
    refine Arr.mem_ker.mpr ⟨h hx, ?_⟩
    refine stack_el_ext s ((stack_lift_on s X f).apply_mem x) s.total.full.zero_mem fun i => ?_
    rw [map_zero, stack_pr_lift_apply s hf]
    exact (Arr.mem_ker.mp (h' i hx)).2

private lemma ob_sum_empty (X Y : C.Ob) (g : ι → C.Arr) : X.sum Y ∅ g = X.zero Y :=
  Arr.ext rfl rfl fun x => by rw [ob_sum_apply', Finset.sum_empty, Ob.zero_apply]

private lemma ob_sum_insert [DecidableEq ι] (X Y : C.Ob) {i : ι} {t : Finset ι}
    (hi : i ∉ t) (k : ι → C.Arr) (hk : Arr.On (k i) X Y) :
    X.sum Y (insert i t) k = k i + X.sum Y t k :=
  Arr.ext (by rw [Arr.src_add (k i) _, hk.src]; rfl)
    (by rw [Arr.tgt_add (k i) _, hk.tgt]; rfl)
    fun x => by
      rw [ob_sum_apply', Finset.sum_insert hi,
        Ob.id_apply (by rw [← hk.tgt]; exact (k i).apply_mem _),
        Arr.apply_id hk.src, Arr.add_apply ⟨hk.src, hk.tgt⟩, ob_sum_apply']

/-- Transport a stack along a total strict-additive map. -/
def mapStack {D : Sheet} (F : C.Map D) [F.Total] [Finite ι] (s : C.Stack ι) : D.Stack ι where
  part i := F.ob (s.part i)
  total := F.ob s.total
  inc i := F.arr (s.inc i)
  pr i := F.arr (s.pr i)
  inc_on i := ⟨by rw [F.src_arr, (s.inc_on i).src], by rw [F.tgt_arr, (s.inc_on i).tgt]⟩
  pr_on i := ⟨by rw [F.src_arr, (s.pr_on i).src], by rw [F.tgt_arr, (s.pr_on i).tgt]⟩
  pr_inc i := by
    rw [← arr_compT F ((s.inc_on i).tgt.trans (s.pr_on i).src.symm), s.pr_inc, arr_idT]
  pr_inc_ne h := by
    rw [← arr_compT F ((s.inc_on _).tgt.trans (s.pr_on _).src.symm), s.pr_inc_ne h, arr_zeroT]
  sum_inc_pr := by
    classical
    let _ : Fintype ι := Fintype.ofFinite ι
    have hsum : ∀ (t : Finset ι) (g : ι → C.Arr), (∀ i ∈ t, Arr.On (g i) s.total s.total) →
        F.arr (s.total.sum s.total t g) = (F.ob s.total).sum (F.ob s.total) t fun i => F.arr (g i) := by
      intro t g hg
      induction t using Finset.induction_on with
      | empty => rw [ob_sum_empty, ob_sum_empty, arr_zeroT]
      | @insert i t hi ih =>
        have hon := hg i (Finset.mem_insert_self ..)
        rw [ob_sum_insert s.total s.total hi g hon,
          arr_addT F ⟨hon.src, hon.tgt⟩,
          ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)),
          ob_sum_insert (F.ob s.total) (F.ob s.total) hi (fun j => F.arr (g j))
            ⟨by rw [F.src_arr, hon.src], by rw [F.tgt_arr, hon.tgt]⟩]
    have h := hsum Finset.univ (fun i => Arr.comp (s.inc i) (s.pr i))
      (fun i _ => (s.inc_on i).comp (s.pr_on i))
    have heq : (fun i => F.arr (Arr.comp (s.inc i) (s.pr i))) =
        fun i => Arr.comp (F.arr (s.inc i)) (F.arr (s.pr i)) :=
      funext fun i => arr_compT F ((s.pr_on i).tgt.trans (s.inc_on i).src.symm)
    rw [heq] at h
    unfold Ob.sumAll
    rw [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι), ← h]
    have hsid : s.total.sum s.total Finset.univ (fun i => Arr.comp (s.inc i) (s.pr i)) = s.total.id := by
      rw [← s.sum_inc_pr]; unfold Ob.sumAll
      rw [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι)]
    rw [hsid, arr_idT]

lemma arr_sumAllT {D : Sheet} (F : C.Map D) [F.Total] [Finite ι]
    {X Y : C.Ob} {f : ι → C.Arr} (hf : ∀ i, Arr.On (f i) X Y) :
    F.arr (X.sumAll Y f) = (F.ob X).sumAll (F.ob Y) fun i => F.arr (f i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsum : ∀ (t : Finset ι),
      F.arr (X.sum Y t f) = (F.ob X).sum (F.ob Y) t fun i => F.arr (f i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => rw [ob_sum_empty, ob_sum_empty, arr_zeroT]
    | @insert i t hi ih =>
      have hon := hf i
      rw [ob_sum_insert X Y hi f hon, arr_addT F ⟨hon.src, hon.tgt⟩, ih,
        ob_sum_insert (F.ob X) (F.ob Y) hi (fun j => F.arr (f j))
          ⟨by rw [F.src_arr, hon.src], by rw [F.tgt_arr, hon.tgt]⟩]
  unfold Ob.sumAll
  rw [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι)]
  exact hsum Finset.univ

lemma arr_liftT {D : Sheet} (F : C.Map D) [F.Total] [Finite ι]
    (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr} (hf : ∀ i, Arr.On (f i) X (s.part i)) :
    F.arr (s.lift X f) = (mapStack F s).lift (F.ob X) fun i => F.arr (f i) := by
  unfold Stack.lift
  rw [arr_sumAllT F (fun i => (s.inc_on i).comp (hf i))]
  exact ob_sumAll_congr _ _ fun i => arr_compT F ((hf i).tgt.trans (s.inc_on i).src.symm)

lemma arr_diagT {D : Sheet} (F : C.Map D) [F.Total] [Finite ι]
    (s t : C.Stack ι) {f : ι → C.Arr} (hf : ∀ i, Arr.On (f i) (s.part i) (t.part i)) :
    F.arr (s.diag t f) = (mapStack F s).diag (mapStack F t) fun i => F.arr (f i) := by
  unfold Stack.diag
  rw [arr_sumAllT F (fun i => ((t.inc_on i).comp (hf i)).comp (s.pr_on i))]
  exact ob_sumAll_congr _ _ fun i => by
    dsimp only
    rw [arr_compT F (by rw [Arr.src_comp, (s.pr_on i).tgt, (hf i).src]),
      arr_compT F ((hf i).tgt.trans (t.inc_on i).src.symm)]
    rfl

/-- Reduction stack `v.red d (s.total) ≅ ⨁ v.red d (s.part i)`. -/
def redStack {W : Coh} [W.Strict] (v : W.Place) (d : ℝ) [Finite ι] (s : W.C.Stack ι) :
    W.C.Stack ι where
  part i := v.red d (s.part i)
  total := v.red d s.total
  inc i := v.redArr d (s.inc i)
  pr i := v.redArr d (s.pr i)
  inc_on i := redArr_on v (s.inc_on i)
  pr_on i := redArr_on v (s.pr_on i)
  pr_inc i := by
    rw [← redArr_comp v d ((s.inc_on i).tgt.trans (s.pr_on i).src.symm), s.pr_inc, redArr_id]
  pr_inc_ne h := by
    rw [← redArr_comp v d ((s.inc_on _).tgt.trans (s.pr_on _).src.symm), s.pr_inc_ne h, redArr_zero_arr]
  sum_inc_pr := by
    classical
    let _ : Fintype ι := Fintype.ofFinite ι
    have hsum : ∀ (t : Finset ι) (g : ι → W.C.Arr), (∀ i ∈ t, Arr.On (g i) s.total s.total) →
        v.redArr d (s.total.sum s.total t g) =
          (v.red d s.total).sum (v.red d s.total) t fun i => v.redArr d (g i) := by
      intro t g hg
      induction t using Finset.induction_on with
      | empty => rw [ob_sum_empty, ob_sum_empty, redArr_zero_arr]
      | @insert i t hi ih =>
        have hon := hg i (Finset.mem_insert_self ..)
        rw [ob_sum_insert s.total s.total hi g hon,
          show v.redArr d (g i + s.total.sum s.total t g) =
            v.redArr d (g i) + v.redArr d (s.total.sum s.total t g) from
            mul_add_arr (v.tape d).id ⟨hon.src, hon.tgt⟩,
          ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)),
          ob_sum_insert (v.red d s.total) (v.red d s.total) hi (fun j => v.redArr d (g j)) (redArr_on v hon)]
    have h := hsum Finset.univ (fun i => Arr.comp (s.inc i) (s.pr i))
      (fun i _ => (s.inc_on i).comp (s.pr_on i))
    have heq : (fun i => v.redArr d (Arr.comp (s.inc i) (s.pr i))) =
        fun i => Arr.comp (v.redArr d (s.inc i)) (v.redArr d (s.pr i)) :=
      funext fun i => redArr_comp v d ((s.pr_on i).tgt.trans (s.inc_on i).src.symm)
    rw [heq] at h
    unfold Ob.sumAll
    rw [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι), ← h]
    have hsid : s.total.sum s.total Finset.univ (fun i => Arr.comp (s.inc i) (s.pr i)) = s.total.id := by
      rw [← s.sum_inc_pr]; unfold Ob.sumAll
      rw [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι)]
    rw [hsid, redArr_id]

lemma redArr_sumAll {W : Coh} [W.Strict] (v : W.Place) (d : ℝ) [Finite ι]
    {X Y : W.C.Ob} {f : ι → W.C.Arr} (hf : ∀ i, Arr.On (f i) X Y) :
    v.redArr d (X.sumAll Y f) = (v.red d X).sumAll (v.red d Y) fun i => v.redArr d (f i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsum : ∀ (t : Finset ι),
      v.redArr d (X.sum Y t f) = (v.red d X).sum (v.red d Y) t fun i => v.redArr d (f i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => rw [ob_sum_empty, ob_sum_empty, redArr_zero_arr]
    | @insert i t hi ih =>
      have hon := hf i
      rw [ob_sum_insert X Y hi f hon,
        show v.redArr d (f i + X.sum Y t f) = v.redArr d (f i) + v.redArr d (X.sum Y t f) from
          mul_add_arr (v.tape d).id ⟨hon.src, hon.tgt⟩,
        ih, ob_sum_insert (v.red d X) (v.red d Y) hi (fun j => v.redArr d (f j)) (redArr_on v hon)]
  unfold Ob.sumAll
  rw [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι)]
  exact hsum Finset.univ

lemma redArr_lift {W : Coh} [W.Strict] (v : W.Place) (d : ℝ) [Finite ι]
    (s : W.C.Stack ι) {X : W.C.Ob} {f : ι → W.C.Arr} (hf : ∀ i, Arr.On (f i) X (s.part i)) :
    v.redArr d (s.lift X f) = (redStack v d s).lift (v.red d X) fun i => v.redArr d (f i) := by
  unfold Stack.lift
  rw [redArr_sumAll v d (fun i => (s.inc_on i).comp (hf i))]
  exact ob_sumAll_congr _ _ fun i => redArr_comp v d ((hf i).tgt.trans (s.inc_on i).src.symm)

lemma redArr_diag {W : Coh} [W.Strict] (v : W.Place) (d : ℝ) [Finite ι]
    (s t : W.C.Stack ι) {f : ι → W.C.Arr} (hf : ∀ i, Arr.On (f i) (s.part i) (t.part i)) :
    v.redArr d (s.diag t f) = (redStack v d s).diag (redStack v d t) fun i => v.redArr d (f i) := by
  unfold Stack.diag
  rw [redArr_sumAll v d (fun i => ((t.inc_on i).comp (hf i)).comp (s.pr_on i))]
  exact ob_sumAll_congr _ _ fun i => by
    dsimp only
    rw [redArr_comp v d (by rw [Arr.src_comp, (s.pr_on i).tgt, (hf i).src]),
      redArr_comp v d ((hf i).tgt.trans (t.inc_on i).src.symm)]
    rfl

lemma bundle_stack {W : Coh} [W.Strict] [Finite ι] (s : W.C.Stack ι)
    (h : ∀ i, W.Bundle (s.part i)) : W.Bundle s.total := by
  refine (W.bundle_iff s.total).mpr fun U hU hη => ?_
  have hzero (i : ι) : (s.pr i).map U = ⊥ :=
    bundle_map_eq_bot (h i) (s.pr_on i).tgt ((s.pr_on i).src.symm ▸ hU)
      (by rw [hη])
  apply bot_unique
  intro x hx
  rw [mem_cut_bot, ← stack_pack_pr_of_mem s (hU hx)]
  have : (fun i => s.pr i x) = fun _ => 0 := funext fun i => by
    have := Arr.mem_map_of_mem (s.pr i) hx
    rw [hzero i, mem_cut_bot] at this
    exact this
  rw [this, stack_pack_zero]

lemma charge_stack_total {C : Sheet} (q : C.Charge) [Fintype ι] (s : C.Stack ι) :
    q.obj s.total = ∑ i, q.obj (s.part i) := by
  classical
  have hmap_sup (i : ι) (t : Finset ι) :
      (s.pr i).map (t.sup fun j => (s.inc j).im) ≤ t.sup fun j => (s.pr i).map (s.inc j).im := by
    induction t using Finset.induction_on with
    | empty => simp [Arr.map_bot]
    | @insert j t' _ ih' =>
      rw [Finset.sup_insert, Arr.map_sup, Finset.sup_insert]
      exact sup_le_sup le_rfl ih'
  have hstep : ∀ (t : Finset ι),
      q (t.sup fun i => (s.inc i).im) = ∑ i ∈ t, q.obj (s.part i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [q.zero]
    | @insert i t hi ih =>
      have hdisj : (s.inc i).im ⊓ (t.sup fun j => (s.inc j).im) = ⊥ := by
        apply bot_unique
        intro x hx
        rw [mem_cut_bot]
        obtain ⟨h1, h2⟩ := hx
        have hmap : (s.pr i).map (t.sup fun j => (s.inc j).im) = ⊥ :=
          bot_unique <| (hmap_sup i t).trans <| Finset.sup_le fun j hj => by
            have hne : i ≠ j := fun e => hi (e ▸ hj)
            rw [← Arr.im_comp, s.pr_inc_ne hne,
              (Arr.eq_zero_iff_im ⟨Ob.src_zero .., Ob.tgt_zero ..⟩).mp rfl]
        have hx0 : s.pr i x = 0 := by
          have := Arr.mem_map_of_mem (s.pr i) h2
          rw [hmap, mem_cut_bot] at this
          exact this
        obtain ⟨y, _, hy⟩ := Arr.mem_im.mp h1
        rw [← hy, ← Arr.apply_id (s.inc_on i).src y, ← stack_pr_inc_same s i y, hy, hx0, map_zero]
      have hmod := q.val (s.inc i).im (t.sup fun j => (s.inc j).im)
      rw [Finset.sup_insert, Finset.sum_insert hi, ← ih]
      rw [hdisj, q.zero, zero_add] at hmod
      have him : q (s.inc i).im = q.obj (s.part i) := by
        have hm : (s.inc i).Mono := mono_of_left_inv (g := s.pr i) (by rw [s.pr_inc, (s.inc_on i).src])
        have e := q.arr_add_ker (s.inc i)
        rw [mono_ker_bot hm, q.zero, add_zero, (s.inc_on i).src] at e
        exact e
      linarith
  have hfull : (Finset.univ.sup fun i => (s.inc i).im) = s.total.full := by
    apply le_antisymm (Finset.sup_le fun i _ => (s.inc_on i).tgt ▸ (s.inc i).im_le_full)
    intro x hx
    rw [← stack_pack_pr_of_mem s hx, stack_pack_eq]
    exact AddSubgroup.sum_mem _ fun i _ =>
      Finset.le_sup (f := fun j => (s.inc j).im) (Finset.mem_univ i)
        ((s.inc i).apply_mem_im (s.pr i x))
  change q s.total.full = _
  rw [← hfull, hstep]

lemma r_stack {W : Coh} [Fintype ι] (s : W.C.Stack ι) :
    W.r s.total = ∑ i, W.r (s.part i) := by
  change (Length.charge W.G).obj (W.η.ob s.total) = _
  exact charge_stack_total (Length.charge W.G) (mapStack W.η s)

end StackHelpers

/-! ### Band and Box helpers -/

section BoxHelpers

lemma band_ell_lt_logPrime (I : Band) (p : Nat.Primes) : I.ell < logPrime p := by
  apply Real.exp_lt_exp.mp
  have h1 : Real.exp I.ell < 2 :=
    (Real.exp_le_exp.mpr I.ell_le).trans_lt
      ((Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans_lt (by norm_num))
  have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have h2 : Real.exp (logPrime p) = p.val :=
    Real.exp_log (by exact_mod_cast p.property.pos)
  linarith

lemma band_nuHi_lt (I : Band) : I.nuHi < I.nuLo * (1 + 2 * I.ell) := by
  have he : Real.exp I.ell < 1 + 2 * I.ell := by
    have h0 := I.ell_pos
    have h1 := I.ell_le
    have hd : 0 < 2 - I.ell := by linarith
    have hbound := Real.exp_le_two_add_div_two_sub (x := I.ell) (by linarith) (by linarith)
    have hstrict : (2 + I.ell) / (2 - I.ell) < 1 + 2 * I.ell := by
      rw [div_lt_iff₀ hd]; nlinarith
    exact hbound.trans_lt hstrict
  have hnu : I.nuHi = I.nuLo * Real.exp I.ell := by
    rw [Band.nuHi, Band.nuLo, ← Real.exp_add]; congr 1; simp [Band.ell]
  rw [hnu]
  exact mul_lt_mul_of_pos_left he I.nuLo_pos

private lemma band_dNu_lt_nuHi_mul_ell (I : Band) : I.dNu < I.nuHi * I.ell := by
  have h1 : 1 - I.ell < Real.exp (-I.ell) := by
    have := Real.add_one_lt_exp (neg_ne_zero.mpr I.ell_pos.ne')
    linarith
  have hlo : I.nuLo = I.nuHi * Real.exp (-I.ell) := by
    rw [Band.nuLo, Band.nuHi, ← Real.exp_add]; congr 1; simp [Band.ell]
  have hp : 0 < I.nuHi := Real.exp_pos _
  rw [Band.dNu, hlo]; nlinarith

lemma box_vol_le_two_mul (B : Box) : B.vol ≤ 2 * B.nuLo * B.mass := by
  have hnu : B.nuHi < 2 * B.nuLo := by
    have h1 := B.band.ell_le
    have h2 : Real.exp B.band.ell < 2 :=
      (Real.exp_le_exp.mpr h1).trans_lt
        ((Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans_lt (by norm_num))
    have hnu_eq : B.nuHi = B.nuLo * Real.exp B.band.ell := by
      change Band.nuHi B.band = Band.nuLo B.band * Real.exp B.band.ell
      rw [Band.nuHi, Band.nuLo, ← Real.exp_add]; congr 1; simp [Band.ell]
    rw [hnu_eq]; nlinarith [B.nuLo_pos]
  have hd : B.dNu ≤ 2 * B.nuLo * B.ell := by
    have := band_dNu_lt_nuHi_mul_ell B.band
    have hpos := B.ell_pos
    change B.dNu < B.nuHi * B.ell at this
    nlinarith
  rw [Box.vol, Box.mass]
  have hh := B.h_nonneg
  nlinarith

lemma band_exists_partition_mem {a b : ℝ} {I : Band} (lo : a ≤ I.lo) (hi : I.hi ≤ b) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Band), Band.Partition a b f ∧ ∃ i, f i = I := by
  have seg (u v : ℝ) (huv : u ≤ v) :
      ∃ (n : ℕ) (g : Fin n → Band), Band.Partition u v g := by
    rcases huv.eq_or_lt with rfl | hlt
    · refine ⟨0, Fin.elim0, fun i => isEmptyElim i, by simp⟩
    let n : ℕ := Nat.ceil ((v - u) / 0.54)
    have hn_pos : 0 < n := Nat.ceil_pos.mpr (by positivity)
    have hstep_pos : 0 < (v - u) / n := div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hn_pos)
    have hstep_le : (v - u) / n ≤ 0.54 := by
      have hc : (v - u) / 0.54 ≤ n := Nat.le_ceil _
      rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 0.54)] at hc
      linarith
    let x (k : ℕ) : ℝ := u + k * ((v - u) / n)
    have hx_mono : Monotone x := fun i j hij => by
      simp only [x]
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      nlinarith
    let g (i : Fin n) : Band :=
      { lo := x i.val
        hi := x (i.val + 1)
        lo_lt_hi := by simp only [x, Nat.cast_add, Nat.cast_one]; linarith
        small := by simp only [x, Nat.cast_add, Nat.cast_one]; linarith }
    have hx0 : x 0 = u := by simp [x]
    have hxn : x n = v := by
      simp only [x]
      rw [mul_div_cancel₀ _ (show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hn_pos.ne')]
      ring
    refine ⟨n, g, ?_, ?_⟩
    · intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact Or.inl (hx_mono h)
      · exact Or.inr (hx_mono h)
    · apply Set.Subset.antisymm
      · exact Set.iUnion_subset fun i => Set.Ioc_subset_Ioc (hx0 ▸ hx_mono (Nat.zero_le _)) (hxn ▸ hx_mono i.isLt)
      · intro y hy
        have : ∀ m : ℕ, y ∈ Set.Ioc (x 0) (x m) → ∃ i < m, y ∈ Set.Ioc (x i) (x (i + 1)) := by
          intro m hm
          induction m with
          | zero => simp at hm
          | succ m ih =>
            rcases le_or_gt y (x m) with hle | hgt
            · obtain ⟨i, hi', hyi⟩ := ih ⟨hm.1, hle⟩
              exact ⟨i, Nat.lt_succ_of_lt hi', hyi⟩
            · exact ⟨m, Nat.lt_succ_self m, ⟨hgt, hm.2⟩⟩
        obtain ⟨i, hi', hyi⟩ := this n (by rwa [hx0, hxn])
        exact Set.mem_iUnion.mpr ⟨⟨i, hi'⟩, hyi⟩
  have append_part {u v w : ℝ} {κ₁ κ₂ : Type} {f₁ : κ₁ → Band} {f₂ : κ₂ → Band}
      (p₁ : Band.Partition u v f₁) (p₂ : Band.Partition v w f₂) (huv : u ≤ v) (hvw : v ≤ w) :
      Band.Partition u w (Sum.elim f₁ f₂) := by
    have p_hi (i : κ₁) : (f₁ i).hi ≤ v := (by
      have : (f₁ i).hi ∈ Set.Ioc u v := by
        rw [← p₁.union_oc]; exact Set.mem_iUnion.mpr ⟨i, (f₁ i).lo_lt_hi, le_rfl⟩
      exact this.2)
    have p_lo (j : κ₂) : v ≤ (f₂ j).lo := by
      have sub : Set.Ioc (f₂ j).lo (f₂ j).hi ⊆ Set.Ioc v w := fun y hy => by
        rw [← p₂.union_oc]; exact Set.mem_iUnion.mpr ⟨j, hy⟩
      exact ((Set.Ioc_subset_Ioc_iff (f₂ j).lo_lt_hi).mp sub).2
    constructor
    · rintro (i | i) (j | j) hne
      · exact p₁.disj (ne_of_apply_ne _ hne)
      · exact Or.inl ((p_hi i).trans (p_lo j))
      · exact Or.inr ((p_hi j).trans (p_lo i))
      · exact p₂.disj (ne_of_apply_ne _ hne)
    · rw [Set.iUnion_sum]
      simp only [Sum.elim_inl, Sum.elim_inr, p₁.union_oc, p₂.union_oc]
      exact Set.Ioc_union_Ioc_eq_Ioc huv hvw
  obtain ⟨n₁, g₁, p₁⟩ := seg a I.lo lo
  obtain ⟨n₂, g₂, p₂⟩ := seg I.hi b hi
  have pI : Band.Partition I.lo I.hi (fun _ : Unit => I) :=
    ⟨fun _ _ h => (h (Subsingleton.elim ..)).elim, by rw [Set.iUnion_const]; rfl⟩
  exact ⟨(Fin n₁ ⊕ Unit) ⊕ Fin n₂, inferInstance, Sum.elim (Sum.elim g₁ (fun _ => I)) g₂,
    append_part (append_part p₁ pI lo I.lo_lt_hi.le) p₂ (lo.trans I.lo_lt_hi.le) hi,
    .inl (.inr ()), rfl⟩

lemma box_exists_period_mem (B : Box) (p : Nat.Primes) :
    ∃ (ι : Type) (_ : Fintype ι) (X : ι → Box), Box.Period p B.h X ∧ ∃ i, X i = B := by
  have hlt := band_ell_lt_logPrime B.band p
  have hi : B.hi ≤ B.lo + logPrime p := by
    change B.hi - B.lo < logPrime p at hlt; linarith
  obtain ⟨ι, _, f, q, i, hf⟩ := band_exists_partition_mem le_rfl hi
  refine ⟨ι, inferInstance, fun j => (f j).box B.h, ⟨⟨B.lo, q⟩, fun _ => max_eq_left B.h_nonneg⟩, i, ?_⟩
  apply Box.ext
  · simp [hf]
  · rw [Band.h_box_of_nonneg _ B.h_nonneg]

private lemma band_part_sum_ell {ι : Type} [Fintype ι] {a b : ℝ} {f : ι → Band}
    (q : Band.Partition a b f) (hab : a ≤ b) :
    ∑ i, (f i).ell = b - a := by
  have hdisj : Pairwise fun i j => Disjoint (Set.Ioc (f i).lo (f i).hi) (Set.Ioc (f j).lo (f j).hi) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hxi hxj => ?_
    rcases q.disj hij with h | h <;> linarith [hxi.1, hxi.2, hxj.1, hxj.2]
  have hvol : MeasureTheory.volume (Set.Ioc a b) = ∑ i, MeasureTheory.volume (Set.Ioc (f i).lo (f i).hi) := by
    rw [← q.union_oc]
    change MeasureTheory.volume (⋃ i, Set.Ioc (f i).lo (f i).hi) = _
    rw [MeasureTheory.measure_iUnion hdisj (fun _ => measurableSet_Ioc), tsum_fintype]
  have hnn (i : ι) : 0 ≤ (f i).hi - (f i).lo := sub_nonneg.mpr (f i).lo_lt_hi.le
  simp only [Real.volume_Ioc] at hvol
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hnn i)] at hvol
  have := congrArg ENNReal.toReal hvol
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hnn i)] at this
  exact this.symm

lemma box_split_sum_mass {ι : Type} [Fintype ι] {B : Box} {X : ι → Box} (part : B.Split X) :
    ∑ i, (X i).mass = B.mass := by
  have hell : ∑ i, (X i).ell = B.ell :=
    band_part_sum_ell part.part B.lo_lt_hi.le
  simp only [Box.mass, part.thick, ← Finset.mul_sum, hell]

lemma box_period_sum_mass {ι : Type} [Fintype ι] {p : Nat.Primes} {t : ℝ} {X : ι → Box}
    (part : Box.Period p t X) : ∑ i, (X i).mass = t * logPrime p := by
  obtain ⟨x, q⟩ := part.exists_part
  have hell : ∑ i, (X i).ell = logPrime p := by
    have := band_part_sum_ell q (le_add_of_nonneg_right (SeedC07.logPrime_pos p).le)
    linarith
  simp only [Box.mass, part.thick, ← Finset.mul_sum, hell]

lemma box_period_disj {ι : Type} {p : Nat.Primes} {t : ℝ} {X : ι → Box}
    (part : Box.Period p t X) : Pairwise fun i j => (X i).band.Disj (X j).band :=
  let ⟨_, q⟩ := part.exists_part; q.disj

lemma box_split_le {ι : Type} {B : Box} {X : ι → Box} (part : B.Split X) (i : ι) :
    X i ≤ B := by
  have sub : Set.Ioc (X i).lo (X i).hi ⊆ Set.Ioc B.lo B.hi := fun y hy => by
    rw [← part.part.union_oc]; exact Set.mem_iUnion.mpr ⟨i, hy⟩
  have h := (Set.Ioc_subset_Ioc_iff (X i).lo_lt_hi).mp sub
  exact ⟨⟨h.2, h.1⟩, (part.thick i).le⟩

/-- Primes giving a one-step downward shift of `A` into `B`. -/
def boxWindow (B A : Box) : Finset Nat.Primes :=
  have hf : ({p : Nat.Primes | A.band.translate (-SeedC07.logPrime p) ≤ B.band}).Finite :=
    ((Set.finite_Iic (Nat.floor (Real.exp (A.lo - B.lo)))).preimage
      (f := fun p : Nat.Primes => p.val) (fun _ _ _ _ h => Subtype.ext h)).subset fun p hp => by
      have hle : SeedC07.logPrime p ≤ A.lo - B.lo := by
        have := hp.1; change B.lo ≤ A.lo + -SeedC07.logPrime p at this; linarith
      have hp' : (p.val : ℝ) ≤ Real.exp (A.lo - B.lo) :=
        (Real.exp_log (by exact_mod_cast p.property.pos)).symm.trans_le (Real.exp_le_exp.mpr hle)
      exact Nat.le_floor hp'
  hf.toFinset

/-- Duration permitted for crossing from `B` to `A`. -/
def boxWindowDepth (B A : Box) (p : Nat.Primes) : ℝ :=
  A.nuLo * pWeight p * (B.h - A.h)

lemma mem_boxWindow {B A : Box} {p : Nat.Primes} :
    p ∈ boxWindow B A ↔ A.band.translate (-SeedC07.logPrime p) ≤ B.band := by
  unfold boxWindow
  exact Set.Finite.mem_toFinset _

lemma boxWindowDepth_nonneg {B A : Box} (h : A.h ≤ B.h) (p : Nat.Primes) :
    0 ≤ boxWindowDepth B A p :=
  mul_nonneg (mul_nonneg A.nuLo_pos.le (pWeight_pos p).le) (sub_nonneg.mpr h)

lemma cross_boxWindow {B A : Box} (h : A.h ≤ B.h) {p : Nat.Primes} (hp : p ∈ boxWindow B A) :
    Box.Cross p (boxWindowDepth B A p) B A := by
  refine ⟨-1, ?_⟩
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  refine ⟨⟨mem_boxWindow.mp hp, h⟩, fun _ => ?_⟩
  have hv : (A.band.translate (-SeedC07.logPrime p)).nuLo ≤ A.nuLo :=
    Real.exp_le_exp.mpr (by simp [(SeedC07.logPrime_pos p).le])
  rw [min_eq_right hv, boxWindowDepth, pWeight, Band.nuLo_translate, Real.exp_neg,
    show Real.exp (SeedC07.logPrime p) = p.val from Real.exp_log (by exact_mod_cast p.property.pos)]
  have heq : A.nuLo * (SeedC07.logPrime p / p.val) * (B.h - A.h) =
      SeedC07.logPrime p * (A.nuLo * (p.val : ℝ)⁻¹) * (B.h - A.h) := by ring
  exact heq.le

end BoxHelpers

/-! ### Radial tail separation, joint stacks, and period local epimorphisms -/

section TailJointPeriod

/-- All shifts by `p` in radial diagram `Y` are isomorphisms. -/
def IsIsoRad {C : Sheet} (Y : C.Radial) (p : Nat.Primes) : Prop :=
  ∀ ⦃u v : ℝ⦄, u ≤ v → (Y.rad p u v).Iso

/-- Each vertex of `Y` embeds into arbitrarily late vertices. -/
structure IsTailSep {C : Sheet} (Y : C.Radial) : Prop where
  valid : Y.Valid
  mono (u : ℝ) : ∃ᶠ v in atTop, ∃ p, (Y.rad p u v).Mono

lemma isIsoRad_tailSep {C : Sheet} {Y : C.Radial} {p : Nat.Primes}
    (hp : IsIsoRad Y p) (hy : Y.Valid) : IsTailSep Y :=
  ⟨hy, fun u => ((eventually_ge_atTop u).mono fun _ hv => ⟨p, (hp hv).1⟩).frequently⟩

lemma isTailSep_ext {C : Sheet} {X Y : C.Radial} {f g : ℝ → C.Arr}
    (hy : IsTailSep Y) (hf : X.IsHom Y f) (hg : X.IsHom Y g) (h : f =ᶠ[atTop] g) : f = g := by
  funext u
  obtain ⟨v, ⟨p, hp⟩, he⟩ := ((hy.mono u).and_eventually h).exists
  exact mono_cancel_left hp ((hf.on u).tgt.trans (hy.valid.rad p u v).src.symm)
    ((hg.on u).tgt.trans (hy.valid.rad p u v).src.symm) (by rw [← hf.rad, ← hg.rad, he])

lemma isTailSep_ext_cancel {C : Sheet} {X Y Z : C.Radial} {f g k : ℝ → C.Arr}
    (hy : IsTailSep Y) (hf : X.IsHom Y f) (hg : X.IsHom Y g) (hk : Z.IsHom X k)
    (he : ∀ᶠ w in atTop, (k w).Epi) (h : ∀ w, Arr.comp (f w) (k w) = Arr.comp (g w) (k w)) :
    f = g :=
  isTailSep_ext hy hf hg (he.mono fun w epi =>
    epi_cancel_right epi ((hf.on w).src.trans (hk.on w).tgt.symm)
      ((hg.on w).src.trans (hk.on w).tgt.symm) (h w))

lemma isIsoRad_extend {C : Sheet} {P : GoodSet} {X Y : C.Radial} {p : Nat.Primes}
    (hp : IsIsoRad Y p) (hx : X.RadialLaws P) (hy : Y.RadialLaws P)
    (b : ℝ) (f : ℝ → C.Arr) (on : ∀ u, Arr.On (f u) (X.obj u) (Y.obj u))
    (comm : ∀ q, ∀ u ≥ b, ∀ v ≥ b,
      Arr.comp (f v) (X.rad q u v) = Arr.comp (Y.rad q u v) (f u)) :
    ∃ g, X.IsHom Y g ∧ ∀ u ≥ b, g u = f u := by
  have ex (u : ℝ) : ∃ a, Arr.On a (X.obj u) (Y.obj u) ∧
      ∀ v ≥ b, u ≤ v → Arr.comp (Y.rad p u v) a = Arr.comp (f v) (X.rad p u v) := by
    let m := max u b
    have hu' : u ≤ m := le_max_left ..
    have hm := hp hu'
    have hinv_on : Arr.On (isoInv hm) (Y.obj m) (Y.obj u) := by
      have := isoInv_on hm; rwa [(hy.valid.rad p u m).src, (hy.valid.rad p u m).tgt] at this
    refine ⟨Arr.comp (isoInv hm) (Arr.comp (f m) (X.rad p u m)),
      ⟨(hx.valid.rad p u m).src, hinv_on.tgt⟩, fun v hb hu => ?_⟩
    have hm' : m ≤ v := max_le hu hb
    rw [← hy.rad_comp p hu' hm', ← hx.rad_comp p hu' hm',
      Arr.comp_assoc, ← Arr.comp_assoc (Y.rad p u m), comp_isoInv hm,
      Arr.id_comp (by rw [Arr.tgt_comp, (on m).tgt, (hy.valid.rad p u m).tgt]),
      ← Arr.comp_assoc, ← comm p m (le_max_right ..) v hb, Arr.comp_assoc]
  choose g ong sq using ex
  refine ⟨g, ?_, fun u hu => mono_cancel_left (hp le_rfl).1
    ((ong u).tgt.trans (hy.valid.rad p u u).src.symm)
    ((on u).tgt.trans (hy.valid.rad p u u).src.symm)
    (by rw [sq u u hu le_rfl, comm p u hu u hu])⟩
  refine Table.isHom_radial ong fun q u v => ?_
  let s := max (max (b - u) (b - v)) 0
  have hs : 0 ≤ s := le_max_right ..
  have hu : b ≤ u + s := sub_le_iff_le_add'.mp ((le_max_left ..).trans (le_max_left ..))
  have hv : b ≤ v + s := sub_le_iff_le_add'.mp ((le_max_right ..).trans (le_max_left ..))
  have diff : v - u = (v + s) - (u + s) := by ring
  apply mono_cancel_left (hp (le_add_of_nonneg_right (a := v) hs)).1
    (by rw [Arr.tgt_comp, (ong v).tgt, (hy.valid.rad p v (v + s)).src])
    (by rw [Arr.tgt_comp, (hy.valid.rad q u v).tgt, (hy.valid.rad p v (v + s)).src])
  rw [← Arr.comp_assoc, sq v (v + s) hv (le_add_of_nonneg_right hs),
    Arr.comp_assoc, hx.rad_comm q p diff, ← Arr.comp_assoc,
    comm q (u + s) hu (v + s) hv, Arr.comp_assoc,
    ← sq u (u + s) hu (le_add_of_nonneg_right hs), ← Arr.comp_assoc,
    ← hy.rad_comm q p diff, Arr.comp_assoc]

lemma isIsoRad_factor {C : Sheet} {P : GoodSet} {X Y Z : C.Radial} {p : Nat.Primes}
    (hp : IsIsoRad Y p) (hx : X.RadialLaws P) (hy : Y.RadialLaws P)
    {k f : ℝ → C.Arr} (hk : Z.IsHom X k) (hf : Z.IsHom Y f)
    (he : ∀ᶠ w in atTop, (k w).Epi) (hker : ∀ᶠ w in atTop, (k w).ker ≤ (f w).ker) :
    ∃ g, X.IsHom Y g ∧ ∀ w, Arr.comp (g w) (k w) = f w := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp (he.and hker)
  have hex (w : ℝ) (hw : b ≤ w) : ∃ m, Arr.On m (X.obj w) (Y.obj w) ∧ Arr.comp m (k w) = f w := by
    obtain ⟨m, hm_on, hm_eq, _⟩ := outOf_exists (hb w hw).1
      ((hf.on w).src.trans (hk.on w).src.symm) (hb w hw).2
    exact ⟨m, by rwa [(hk.on w).tgt, (hf.on w).tgt] at hm_on, hm_eq⟩
  let m (w : ℝ) : C.Arr := if hw : b ≤ w then (hex w hw).choose else (X.obj w).zero (Y.obj w)
  have on (w : ℝ) : Arr.On (m w) (X.obj w) (Y.obj w) := by
    by_cases hw : b ≤ w
    · simp only [m, dite_eq_left hw]; exact (hex w hw).choose_spec.1
    · simp only [m, dite_eq_right hw]; exact zero_on _ _
  have out (w : ℝ) (hw : b ≤ w) : Arr.comp (m w) (k w) = f w := by
    simp only [m, dite_eq_left hw]; exact (hex w hw).choose_spec.2
  obtain ⟨g, hg, heq⟩ := isIsoRad_extend hp hx hy b m on (fun q u hu v hv =>
    epi_cancel_right (hb u hu).1 (by rw [Arr.src_comp, (hx.valid.rad q u v).src, (hk.on u).tgt])
      (by rw [Arr.src_comp, (on u).src, (hk.on u).tgt])
      (by rw [Arr.comp_assoc, ← hk.rad, ← Arr.comp_assoc, out v hv, hf.rad, Arr.comp_assoc, out u hu]))
  refine ⟨g, hg, congrFun (isTailSep_ext (isIsoRad_tailSep hp hy.valid) (tbl_isHom_comp hg hk) hf
    ((eventually_ge_atTop b).mono fun w hw => show Arr.comp (g w) (k w) = f w by rw [heq w hw, out w hw]))⟩

lemma isHom_epi_of_tail {C : Sheet} {X Y : C.Radial} {f : ℝ → C.Arr}
    (hf : X.IsHom Y f) (hx : X.Valid) (hy : Y.Valid)
    {p : Nat.Primes} (hxp : IsIsoRad X p) (hyp : IsIsoRad Y p)
    (he : ∀ᶠ w in atTop, (f w).Epi) (w : ℝ) : (f w).Epi := by
  obtain ⟨u, hu, he⟩ := ((eventually_ge_atTop w).and he).exists
  have h1 := epi_comp (epi_comp (isoInv_epi (hyp hu)) he
      ((hf.on u).tgt.trans ((hy.rad p w u).tgt.symm.trans (isoInv_on (hyp hu)).src.symm)))
    (hxp hu).2 ((hx.rad p w u).tgt.trans (hf.on u).src.symm)
  rw [Arr.comp_assoc, hf.rad, ← Arr.comp_assoc, isoInv_comp (hyp hu),
    Arr.id_comp ((hf.on w).tgt.trans (hy.rad p w u).src.symm)] at h1
  exact h1

lemma epi_of_comp_epi {C : Sheet} {f g : C.Arr} (h : (Arr.comp g f).Epi) : g.Epi :=
  le_antisymm g.im_le_full (by rw [← Arr.tgt_comp, ← h.im]; exact Arr.im_comp_le_im ..)

/-- Slot stack radial diagram. -/
def slotsRadial {W : Coh} {ι : Type*} [Finite ι] (F : W.C.RF) (A : ι → Box) : W.C.Radial where
  obj w := (F.slots A w).total
  arr e := (F.slots A e.src).diag (F.slots A e.tgt) fun i => (F.slot (A i)).arr e

lemma valid_slotsRadial {W : Coh} {ι : Type*} [Finite ι] (F : W.C.RF) (A : ι → Box) :
    (slotsRadial F A).Valid :=
  fun _ => stack_diag_on ..

lemma red_slotsRadial_isoRad {W : Coh} [W.Strict] {ι : Type*} [Finite ι]
    (v : W.Place) (d : ℝ) {F : W.C.RF} (hF : F.Valid) (A : ι → Box) (p : Nat.Primes)
    (hp : ∀ i, ∀ ⦃u v' : ℝ⦄, u ≤ v' → (v.redArr d ((F.slot (A i)).rad p u v')).Iso) :
    ∀ ⦃u v' : ℝ⦄, u ≤ v' → (v.redArr d ((slotsRadial F A).rad p u v')).Iso := by
  intro u v' huv
  have hr : (slotsRadial F A).rad p u v' =
      (F.slots A u).diag (F.slots A v') fun i => (F.slot (A i)).rad p u v' := rfl
  rw [hr, redArr_diag v d (F.slots A u) (F.slots A v') (fun i => (hF.slot (A i)).rad p u v')]
  exact stack_iso_diag _ _ (fun i => redArr_on v ((hF.slot (A i)).rad p u v')) (fun i => hp i huv)

lemma red_eval_epi_of_joint {W : Coh} [W.Strict] {ι : Type*} [Finite ι]
    {F : W.C.RF} (h : F.Valid) (v : W.Place) (d : ℝ)
    {A : ι → Box} {w : ℝ} (he : (v.redArr d (F.joint A w)).Epi) (i : ι) :
    (v.redArr d (F.eval (A i) w)).Epi := by
  have hp := stack_pr_lift (F.slots A w) (fun j => h.eval (A j) w) i
  have h1 := congrArg (v.redArr d) hp
  rw [redArr_comp v d ((stack_lift_on ..).tgt.trans ((F.slots A w).pr_on i).src.symm)] at h1
  rw [← h1]
  exact epi_comp (epi_redArr v d (stack_epi_pr (F.slots A w) i)) he
    (by rw [tgt_redArr, src_redArr, (stack_lift_on ..).tgt, ((F.slots A w).pr_on i).src])

lemma epi_arr_joint_iff {W : Coh} [W.Strict] {ι : Type*} [Finite ι]
    {F : W.C.RF} (h : F.Valid) (A : ι → Box) (w : ℝ) :
    (W.η.arr (F.joint A w)).Epi ↔
      ∀ y : ι → W.G.El, (∀ i, y i ∈ (W.η.ob (F.S (A i) w)).full) →
        ∃ x ∈ (W.η.ob (F.T w)).full, ∀ i, W.η.arr (F.eval (A i) w) x = y i := by
  rw [Table.joint, arr_liftT W.η (F.slots A w) (fun i => h.eval (A i) w)]
  exact stack_epi_lift_iff (mapStack W.η (F.slots A w))
    (fun i => ⟨by rw [W.η.src_arr, (h.eval (A i) w).src], by rw [W.η.tgt_arr, (h.eval (A i) w).tgt]; rfl⟩)

lemma ker_arr_joint_iff {W : Coh} [W.Strict] {ι : Type*} [Finite ι]
    {F : W.C.RF} (h : F.Valid) (A : ι → Box) (w : ℝ) (U : W.G.Cut) :
    U ≤ (W.η.arr (F.joint A w)).ker ↔
      U ≤ (W.η.ob (F.T w)).full ∧ ∀ i, U ≤ (W.η.arr (F.eval (A i) w)).ker := by
  rw [Table.joint, arr_liftT W.η (F.slots A w) (fun i => h.eval (A i) w)]
  exact stack_ker_lift_iff (mapStack W.η (F.slots A w))
    (fun i => ⟨by rw [W.η.src_arr, (h.eval (A i) w).src], by rw [W.η.tgt_arr, (h.eval (A i) w).tgt]; rfl⟩)

lemma epi_arr_eval_of_joint {W : Coh} [W.Strict] {ι : Type*} [Finite ι]
    {F : W.C.RF} (h : F.Valid) {A : ι → Box} {w : ℝ}
    (he : (W.η.arr (F.joint A w)).Epi) (i : ι) : (W.η.arr (F.eval (A i) w)).Epi := by
  have hp := stack_pr_lift (F.slots A w) (fun j => h.eval (A j) w) i
  have h1 := congrArg W.η.arr hp
  rw [arr_compT W.η ((stack_lift_on ..).tgt.trans ((F.slots A w).pr_on i).src.symm)] at h1
  rw [← h1]
  exact epi_comp (epi_arrT W.η (stack_epi_pr (F.slots A w) i)) he
    (by rw [W.η.tgt_arr, W.η.src_arr, (stack_lift_on ..).tgt, ((F.slots A w).pr_on i).src])

lemma red_joint_hom {W : Coh} [W.Strict] {P : GoodSet} {ι : Type*} [Finite ι]
    {F : W.C.RF} (h : F.RFLaws P) (A : ι → Box) :
    F.tape.IsHom (slotsRadial F A) (F.joint A) := by
  refine Table.isHom_radial (fun w => F.joint_on A w) fun p u v => ?_
  unfold Table.joint
  rw [stack_lift_comp _ (h.tape_laws.valid.rad p u v),
    show (slotsRadial F A).rad p u v =
      (F.slots A u).diag (F.slots A v) (fun i => (F.slot (A i)).rad p u v) from rfl,
    stack_diag_lift _ _ (fun i => (h.slot_laws (A i)).valid.rad p u v)]
  exact congrArg _ (funext fun i => (h.eval_hom (A i)).rad p u v)

lemma period_localEpi_joint {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
    (h : F.PeriodRF P) {p : Nat.Primes} (hp : p ∈ P) {t : ℝ} {ι : Type} [Finite ι]
    {A : ι → Box} (part : Box.Period p t A) {w : ℝ} (hw : t * logPrime p ≤ w) :
    (W.place (some p)).LocalEpi (F.joint A w) := by
  intro d hd
  obtain ⟨q, hq, ne⟩ := P.exists_mem_ne p
  have hper := (h.period hp part d hd).2
  have hrad := (red_slotsRadial_isoRad (W.place (some p)) d h.valid A q
    (fun i u v huv => h.other (A i) hp hq ne.symm huv d hd) hw).2
  have hcomm := congrArg ((W.place (some p)).redArr d) ((red_joint_hom h.toRFLaws A).rad q (t * logPrime p) w)
  rw [redArr_comp _ d ((h.valid.tape.rad ..).tgt.trans (F.joint_on A w).src.symm),
    redArr_comp _ d ((F.joint_on A _).tgt.trans ((valid_slotsRadial F A).rad q _ _).src.symm)] at hcomm
  exact epi_of_comp_epi (hcomm ▸ epi_comp hrad hper
    (by rw [tgt_redArr, src_redArr, (F.joint_on A _).tgt, ((valid_slotsRadial F A).rad q _ _).src]; rfl))

lemma period_localEpi_eval {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
    (h : F.PeriodRF P) {p : Nat.Primes} (hp : p ∈ P) {B : Box} {w : ℝ}
    (hw : B.h * logPrime p ≤ w) : (W.place (some p)).LocalEpi (F.eval B w) := by
  obtain ⟨_, _, A, part, i, rfl⟩ := box_exists_period_mem B p
  intro d hd
  exact red_eval_epi_of_joint h.valid (W.place (some p)) d (period_localEpi_joint h hp part hw d hd) i

lemma period_eventually_epi_red_eval {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
    (h : F.PeriodRF P) {p : Nat.Primes} (hp : p ∈ P) (B : Box) {d : ℝ} (hd : 0 ≤ d) :
    ∀ᶠ w in atTop, ((W.place (some p)).redArr d (F.eval B w)).Epi :=
  (eventually_ge_atTop (B.h * logPrime p)).mono fun _ hw => period_localEpi_eval h hp hw d hd

lemma period_localEpi_res {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
    (h : F.PeriodRF P) {p : Nat.Primes} (hp : p ∈ P) {B A : Box} (ha : A ≤ B) (w : ℝ) :
    (W.place (some p)).LocalEpi (F.res B A w) := by
  obtain ⟨q, hq, ne⟩ := P.exists_mem_ne p
  intro d hd
  obtain ⟨u, hwu, he⟩ := ((eventually_ge_atTop w).and (period_eventually_epi_red_eval h hp A hd)).exists
  have hres_u : ((W.place (some p)).redArr d (F.res B A u)).Epi := by
    have := congrArg ((W.place (some p)).redArr d) (h.res_eval ha u)
    rw [redArr_comp _ d ((h.valid.eval B u).tgt.trans (h.valid.res B A u).src.symm)] at this
    exact epi_of_comp_epi (this ▸ he)
  have hsq := congrArg ((W.place (some p)).redArr d) ((h.res_hom B A).rad q w u)
  rw [redArr_comp _ d (by rw [((h.valid.slot B).rad q w u).tgt, (h.valid.res B A u).src]),
    redArr_comp _ d (by rw [(h.valid.res B A w).tgt, ((h.valid.slot A).rad q w u).src])] at hsq
  have hiso_b := h.other B hp hq ne.symm hwu d hd
  have hiso_a := h.other A hp hq ne.symm hwu d hd
  have hcomp := epi_comp (isoInv_epi hiso_a) (epi_comp hres_u hiso_b.2
    (by rw [tgt_redArr, src_redArr, ((h.valid.slot B).rad q w u).tgt, (h.valid.res B A u).src]))
    (by rw [Arr.tgt_comp, tgt_redArr, (h.valid.res B A u).tgt, (isoInv_on hiso_a).src,
      tgt_redArr, ((h.valid.slot A).rad q w u).tgt])
  rw [hsq, ← Arr.comp_assoc, isoInv_comp hiso_a,
    Arr.id_comp (by rw [tgt_redArr, (h.valid.res B A w).tgt, src_redArr, ((h.valid.slot A).rad q w u).src])] at hcomp
  exact hcomp

lemma period_epi_eta_res {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
    (h : F.PeriodRF P) {B A : Box} (ha : A ≤ B) (w : ℝ) :
    (W.η.arr (F.res B A w)).Epi := by
  obtain ⟨p, hp⟩ := P.exists_mem
  exact localEpi_generic (period_localEpi_res h hp ha w) (h.valid.res B A w).tgt (h.bundle_S A w)

lemma isogeny_rad_of_period {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
    (h : F.PeriodRF P) {p : Nat.Primes} (hp : p ∈ P) (B : Box) {u v : ℝ} (hu : u ≤ v) :
    W.Isogeny (F.S B u) (F.S B v) ((F.slot B).rad p u v) := by
  obtain ⟨q, hq, ne⟩ := P.exists_mem_ne p
  exact localIso_isogeny (h.other B hq hp ne hu) ((h.valid.slot B).rad p u v)
    (h.bundle_S B u) (h.bundle_S B v)

lemma period_iso_period {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
    (h : F.BaseRF P) {p : Nat.Primes} (hp : p ∈ P) {t : ℝ} {ι : Type} [Finite ι]
    {A : ι → Box} (part : Box.Period p t A) :
    (W.η.arr (F.joint A (t * logPrime p))).Iso :=
  localIso_generic (h.period hp part) (F.joint_on A _) (h.bundle_T _)
    ((bundle_stack (F.slots A _) fun i => h.bundle_S (A i) _))

lemma period_epi_eval {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
    (h : F.PeriodRF P) {p : Nat.Primes} (hp : p ∈ P) {B : Box} {w : ℝ}
    (hw : B.h * logPrime p ≤ w) : (W.η.arr (F.eval B w)).Epi :=
  localEpi_generic (period_localEpi_eval h hp hw) (h.valid.eval B w).tgt (h.bundle_S B w)

end TailJointPeriod

end Conjectures.Bsd.ClosureC07PrslotTheoryAux
