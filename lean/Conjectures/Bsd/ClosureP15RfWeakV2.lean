import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact3
import Conjectures.Bsd.ClosureExportRadcomC10C13g
import Conjectures.Bsd.ClosureP15RfPeriodV2
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.SeedC03.Sheet

open Filter Conjectures.Bsd.SeedC07
namespace WeakMap

/-- Complete the prescribed first band by adding short intervals on the right. -/
theorem fill (B : Box) (n : ℕ) {b : ℝ} (hb : B.hi ≤ b) (hn : b ≤ B.hi + n * 0.54) :
    ∃ (ι : Type) (_ : Fintype ι) (L : ι → Box) (j : ι),
      L j = B ∧ Band.Partition B.lo b (fun i => (L i).band) ∧
      (∀ i, (L i).h = B.h) ∧ ∀ i, (L i).hi ≤ b := by
  classical
  induction n generalizing b with
  | zero =>
    push_cast at hn
    have he : b = B.hi := by linarith
    subst b
    refine ⟨Unit, inferInstance, fun _ => B, (), rfl, ⟨?_,?_⟩, fun _ => rfl, fun _ => le_rfl⟩
    · exact fun i j h => False.elim (h (Subsingleton.elim i j))
    · exact Set.iUnion_const _
  | succ n ih =>
    push_cast at hn
    by_cases hs : b ≤ B.hi + n * 0.54
    · exact ih hb hs
    let c := B.hi + n * 0.54
    have h0 : B.hi ≤ c := le_add_of_nonneg_right (by positivity)
    have h1 : c < b := lt_of_not_ge hs
    obtain ⟨ι,it,L,j,hj,hp,ht,hu⟩ := ih h0 le_rfl
    let U : Box := ⟨⟨c,b,h1,by dsimp [c]; linarith⟩,B.h,B.h_nonneg⟩
    let R : Option ι → Box := fun i => i.elim U L
    refine ⟨Option ι,inferInstance,R,some j,hj,⟨?_,?_⟩,?_,?_⟩
    · intro i k hne
      match i,k with
      | none,none => exact (hne rfl).elim
      | some i,none => exact Or.inl (hu i)
      | none,some k => exact Or.inr (hu k)
      | some i,some k => exact hp.disj (fun h => hne (congrArg some h))
    · rw [Set.iUnion_option]
      change Set.Ioc c b ∪ (⋃ i, (L i).band.oc) = _
      rw [hp.union_oc, Set.union_comm, Set.Ioc_union_Ioc_eq_Ioc (B.lo_lt_hi.le.trans h0) h1.le]
    · rintro (_|i)
      · rfl
      · exact ht i
    · rintro (_|i)
      · exact le_rfl
      · exact (hu i).trans h1.le

theorem cover (B : Box) (p : Nat.Primes) :
    ∃ (ι : Type) (_ : Fintype ι) (L : ι → Box) (j : ι),
      L j = B ∧ Box.Period p B.h L := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((B.lo + logPrime p - B.hi) / 0.54)
  have hp := B.band.ell_lt_logPrime p
  unfold Band.ell at hp
  rw [div_lt_iff₀ (by norm_num : (0:ℝ)<0.54)] at hn
  obtain ⟨ι,it,L,j,hj,hp,ht,_⟩ := fill B n (b := B.lo + logPrime p) (by linarith) (by linarith)
  exact ⟨ι,it,L,j,hj,⟨⟨B.lo,hp⟩,ht⟩⟩


variable {C D : Sheet} {W V : Coh} [W.Here] [V.Here] {Y : W.C.RF}

omit [W.Here] in
theorem component (hy : Y.Valid) {ι : Type} [Fintype ι] (L : ι → Box) (w : ℝ) (j : ι) :
    ((Y.slots L w).pr j).comp (Y.joint L w) = Y.eval (L j) w := by
  classical
  let S := Y.slots L w
  let a := fun i => (S.inc i).comp (Y.eval (L i) w)
  have ha (i : ι) : (a i).On (Y.T w) S.total :=
    ⟨(hy.eval _ _).src, (S.inc_on i).tgt⟩
  refine Arr.ext ((Y.joint_on L w).src.trans (hy.eval (L j) w).src.symm)
    ((S.pr_on j).tgt.trans (hy.eval (L j) w).tgt.symm) ?_
  intro x
  change (S.pr j).run (((Y.T w).sumAll S.total a).run x) = _
  rw [Ob.sumAll_apply ha, map_sum, Finset.sum_eq_single j]
  · change (((S.pr j).comp (S.inc j)).comp (Y.eval (L j) w)).run x = _
    rw [S.pr_inc, Arr.id_comp (show (Y.eval (L j) w).tgt = S.part j from (hy.eval _ _).tgt)]
  · intro i _ h
    change (((S.pr j).comp (S.inc i)).comp (Y.eval (L i) w)).run x = _
    rw [S.pr_inc_ne h.symm, Arr.zero_comp, Ob.zero_apply]
  · simp

theorem tens_comp [C.Tensor] (T : C.Ob) {g f : C.Arr} (e : f.tgt = g.src) :
    T.id * g.comp f = (T.id * g).comp (T.id * f) := by
  rw [← Tensor.comp_mul_comp (f := T.id) (g := T.id) (h := g) (k := f) rfl e,
    Arr.comp_id (f := T.id) (X := T) rfl]

theorem start_epi {P : GoodSet} (h : Y.BaseRF P) {p : Nat.Primes} (hp : p ∈ P)
    {d : ℝ} (hd : 0 ≤ d) (B : Box) :
    ((W.place p).redArr d (Y.eval B (B.h * logPrime p))).Epi := by
  obtain ⟨ι,it,L,j,hj,part⟩ := cover B p
  let T := (W.place p).tape d
  let w := B.h * logPrime p
  let S := Y.slots L w
  have proj : (T.id * S.pr j).Epi := by
    apply Arr.epi_of_right_inv (g := T.id * S.inc j)
    rw [← tens_comp T ((S.inc_on j).tgt.trans (S.pr_on j).src.symm), S.pr_inc, Tensor.tgt_mul,
      (S.pr_on _).tgt, Tensor.id_mul]
    rfl
  have hmid : (T.id * Y.joint L w).tgt = (T.id * S.pr j).src := by
    rw [Tensor.src_mul, Tensor.tgt_mul, (Y.joint_on L w).tgt, (S.pr_on _).src]
    rfl
  have out := proj.comp (h.period hp part d hd).2 hmid
  change ((T.id * S.pr j).comp (T.id * Y.joint L w)).Epi at out
  rw [← tens_comp T ((Y.joint_on L w).tgt.trans (S.pr_on j).src.symm)] at out
  have hjoint : (S.pr j).comp (Y.joint L w) = Y.eval B w :=
    (component h.valid L w j).trans (by rw [hj])
  rw [hjoint] at out
  exact out


theorem eventually_epi {P : GoodSet} (h : Y.PeriodRF P) {p : Nat.Primes} (hp : p ∈ P)
    {d : ℝ} (hd : 0 ≤ d) (B : Box) :
    ∀ᶠ w in atTop, ((W.place p).redArr d (Y.eval B w)).Epi := by
  obtain ⟨q,hq⟩ := (P.cofinite.insert p).exists_notMem
  have hne : p ≠ q := fun he => hq (Set.mem_insert_iff.mpr (Or.inl he.symm))
  have hq' : q ∈ P := by
    by_contra hn
    exact hq (Set.mem_insert_iff.mpr (Or.inr hn))
  let u := B.h * logPrime p
  let T := (W.place p).tape d
  filter_upwards [eventually_ge_atTop u] with v huv
  have e₁ := ((h.valid.eval B u).tgt.trans ((h.valid.slot B).rad q u v).src.symm)
  have e₂ := ((h.valid.tape.rad q u v).tgt.trans (h.valid.eval B v).src.symm)
  have ht : (T.id * Y.eval B u).tgt = (T.id * (Y.slot B).rad q u v).src := by
    rw [Tensor.tgt_mul,Tensor.src_mul,e₁]; rfl
  have e : ((T.id * (Y.slot B).rad q u v).comp (T.id * Y.eval B u)).Epi :=
    (h.other B hp hq' hne huv d hd).2.comp (start_epi h.toBaseRF hp hd B) ht
  have comm : (Y.eval B v).comp (Y.tape.rad q u v) = ((Y.slot B).rad q u v).comp (Y.eval B u) :=
    (h.eval_hom B).comm ⟨q,u,v⟩
  rw [← tens_comp T e₁, ← comm, tens_comp T e₂] at e
  exact e.of_comp

theorem ker_map [C.Tensor] (F : C.Map D) [F.Total] {f g : C.Arr}
    (he : f.Epi) (hs : g.src = f.src) (hk : f.ker ≤ g.ker) :
    (F.arr f).ker ≤ (F.arr g).ker := by
  obtain ⟨u,hu,rfl⟩ := (Arr.exists_eq_comp_iff he hs).mpr hk
  rw [F.arr_compT _ _ hu.src.symm]
  exact Arr.ker_le_ker_comp _ _

theorem transfer {F : W.C.Map V.C} [F.Total] {z : ℝ} (H : Coh.PreservesRF F z)
    {P : GoodSet} (h : Y.WeakRF P) (s : (F.table Y).SharpRF P) : (F.table Y).WeakRF P where
  toSharpRF := s
  bound := h.bound.imp (fun _ => H.bound)
  crossing {p} hp {d} hd {B A} align := by
    filter_upwards [h.crossing hp hd align, eventually_epi h.toPeriodRF hp hd B] with w hk he
    change ((V.place p).redArr d (F.arr (Y.eval B w))).ker ≤
      ((V.place p).redArr d (F.arr (Y.eval A w))).ker
    rw [← H.redArr,← H.redArr]
    refine ker_map F he ?_ hk
    unfold Coh.Place.redArr
    rw [Tensor.src_mul,Tensor.src_mul,(h.valid.eval A w).src,(h.valid.eval B w).src]
end WeakMap

namespace WeakMap

theorem mapped {W V : Coh} [W.Here] [V.Here] {F : W.C.Map V.C} [F.Total]
    {z : ℝ} (H : Coh.PreservesRF F z) {P : GoodSet} {Y : W.C.RF} (h : Y.WeakRF P) :
    (F.table Y).WeakRF P := by
  apply transfer H h
  refine ⟨Conjectures.Bsd.ClosureP15RfPeriodV2 H h.toPeriodRF, ?_⟩
  intro B p hp u v hu
  exact H.sharp (h.sharp B hp hu)

end WeakMap

theorem Conjectures.Bsd.ClosureP15RfWeakV2 : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [W.Here] [V.Here]
    {F : W.C.Map V.C} [F.Total] {z : ℝ} (H : Conjectures.Bsd.SeedC03.Coh.PreservesRF F z)
    {P : Conjectures.Bsd.SeedC04.GoodSet} {Y : W.C.RF} (h : Y.WeakRF P), (F.table Y).WeakRF P) := by
  intro W V _ _ F _ z H P Y h
  exact WeakMap.mapped H h
