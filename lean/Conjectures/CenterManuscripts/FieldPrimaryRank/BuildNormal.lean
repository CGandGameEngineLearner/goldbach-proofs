import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.BuildBox

namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon

open Polynomial
namespace Build

variable {K : Type} [Field K] [NumberField K] {H : IntermediateField K (L K)}

lemma finiteCover (s : Set (L K)) (hs : s.Finite) :
    ∃ H : IntermediateField K (L K), NumberField H ∧ Normal ℚ H ∧ ∀ x ∈ s, x ∈ H := by
  let J := IntermediateField.adjoin K s
  have := hs.to_subtype
  have hJ : FiniteDimensional K J :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hn : NumberField J := NumberField.of_module_finite K J
  let U := J.restrictScalars ℚ
  have hu : FiniteDimensional ℚ U := by change FiniteDimensional ℚ J; infer_instance
  let N := IntermediateField.normalClosure ℚ U (L K)
  have hN := IntermediateField.le_normalClosure U
  let H : IntermediateField K (L K) :=
    N.toSubfield.toIntermediateField (fun x => hN (J.algebraMap_mem x))
  have hf : FiniteDimensional ℚ H := by change FiniteDimensional ℚ N;infer_instance
  have : Algebra.IsAlgebraic ℚ (L K) := Algebra.IsAlgebraic.trans ℚ K (L K)
  have : Normal ℚ (L K) := Normal.mk (fun x => IsAlgClosed.splits _)
  have hnorm : Normal ℚ H := by change Normal ℚ N;infer_instance
  exact ⟨H,NumberField.mk,hnorm,fun x hx => hN (IntermediateField.mem_adjoin_of_mem K hx)⟩

def Holds (H : IntermediateField K (L K)) (u : A) :=
  ∀ w ∈ (pol u).aroots (L K), w ∈ H

lemma cover_words (ws : List A) (x : L K) :
    ∃ H : IntermediateField K (L K), NumberField H ∧ Normal ℚ H ∧
      x ∈ H ∧ ∀ u ∈ ws, Holds H u := by
  let U := fun u => {w | w ∈ (pol u).aroots (L K)}
  have ht : ∀ u, (U u).Finite := fun u => by
    exact (((pol u).aroots (L K)).toFinset.finite_toSet.subset (fun _ h => Multiset.mem_toFinset.mpr h))
  let s := ⋃ u ∈ {u | u ∈ ws}, U u
  have hs : s.Finite := ws.finite_toSet.biUnion (fun u _ => ht u)
  obtain ⟨H,hf,hn,hh⟩ := finiteCover (insert x s) (hs.insert x)
  refine ⟨H,hf,hn,hh _ (Set.mem_insert _ _),?_⟩
  exact fun u hu w hw => hh w (.inr (Set.mem_biUnion hu hw))

lemma list_witness {X Y : Type} (f : X → Y) (l : List Y)
    (hl : ∀ y ∈ l, ∃ x, f x = y) : ∃ xs : List X, xs.map f = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons y ys ih =>
    obtain ⟨x,rfl⟩ := hl y List.mem_cons_self
    obtain ⟨xs,rfl⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    exact ⟨x::xs,rfl⟩

variable [NumberField H] {β : H} {h : A}

lemma read_eq (u : A) : readH β u = aeval (β:L K) (pol u) := via H.val.toRingHom β u

omit [NumberField K] in
lemma read_mem (u : A) : readH β u ∈ H := (val β u).property

omit [NumberField K] in
lemma read_surj (hb : valid β h) (x : L K) (hx : x ∈ H) : ∃ u : A, readH β u = x := by
  obtain ⟨u,hu⟩ := (show Function.Surjective (val β) from FieldRect.val_onto β hb.2) ⟨x,hx⟩
  exact ⟨u,congrArg H.val hu⟩

lemma table_exists (T : Ops) (hb : valid β h) {u : A} (hu : (pol u).Monic)
    (ht : Holds H u) : ∃ xs, table T h u xs = true := by
  obtain ⟨xs,hx⟩ := list_witness (readH β) ((pol u).aroots (L K)).toList
    (fun w hw => read_surj hb w (ht w (Multiset.mem_toList.mp hw)))
  have hv : T.Models h (readH β) := (T.models β hb).map H.val.toRingHom
  exact ⟨xs,(table_spec hv hu _).mpr (by rw [hx,Multiset.coe_toList])⟩

lemma holds_of_table {T : Ops} (hb : valid β h) {u : A} (hu : (pol u).Monic)
    {xs : List A} (ht : table T h u xs = true) : Holds H u := by
  have hv : T.Models h (readH β) := (T.models β hb).map H.val.toRingHom
  intro w hw
  rw [← (table_spec hv hu _).mp ht,Multiset.mem_coe,List.mem_map] at hw
  obtain ⟨u,_,rfl⟩ := hw
  exact read_mem _

lemma normal_iff (hb : valid β h) : Normal ℚ H ↔ Holds H h := by
  have : Algebra.IsAlgebraic ℚ (L K) := Algebra.IsAlgebraic.trans ℚ K (L K)
  have : Normal ℚ (L K) := Normal.mk (fun x => IsAlgClosed.splits _)
  let U := H.restrictScalars ℚ
  change Normal ℚ U ↔ _
  rw [IntermediateField.normal_iff_forall_fieldRange_le]
  constructor
  · intro hn w hw
    have he := (mem_aroots.mp hw).2
    rw [← hb.1] at he
    obtain ⟨σ,rfl⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
      (fun y => ⟨IsIntegral.of_finite ℚ y,IsAlgClosed.splits _⟩) he
    exact hn σ ⟨β,rfl⟩
  intro hr σ x hx
  obtain ⟨y,rfl⟩ := hx
  change σ y ∈ H
  change (H →ₐ[ℚ] L K) at σ
  change H at y
  have hm : σ β ∈ H := by
    apply hr
    rw [mem_aroots,← hb.1,aeval_algHom_apply,minpoly.aeval,map_zero]
    exact ⟨minpoly.ne_zero (IsIntegral.of_finite ℚ β),rfl⟩
  obtain ⟨c,hc⟩ := (show Function.Surjective (val β) from FieldRect.val_onto β hb.2) y
  have he : σ y = readH (⟨σ β,hm⟩ : H) c := by
    rw [← hc,read_eq];exact via σ.toRingHom β c
  exact he.symm ▸ (read_mem (β:=⟨σ β,hm⟩) (H:=H) c)

end Build

end
end PRank
