import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaEcMrp.MrpInitial

/-!
Faithful plain-term signature export for RADCOM MRP/Record subtree
(MRP/Record/{Basis,Budget,Close,Control,Core,Double,Endpoint,Grid,Laws,
Selection,Statement,Test,Toll,...}.lean; 32 source files, 4,638 lines).
-/

noncomputable section

namespace Conjectures.Bsd.MegaEcMrp.MRP

/-- Record upper cut across all sectors. -/
def Test.recHi {C : MrpSheet} {J Λ : Type} [Fintype J] [Fintype Λ]
    (t : Test C J) (X : C.Stack Λ) (π : Λ → Equiv.Perm J) (r : Record J) : C.Cut :=
  letI := C.lat; letI := C.bot
  Finset.univ.sup fun s => C.mulCut (t.siteHi (π s) r) (C.im (X.inc s))

/-- Record lower cut across all sectors. -/
def Test.recLo {C : MrpSheet} {J Λ : Type} [Fintype J] [Fintype Λ]
    (t : Test C J) (X : C.Stack Λ) (π : Λ → Equiv.Perm J) (r : Record J) : C.Cut :=
  letI := C.lat; letI := C.bot
  Finset.univ.sup fun s => C.mulCut (t.siteLo (π s) r) (C.im (X.inc s))

/-- Record slice witnessing stack `Y` as a record grade. -/
structure Test.Shows {C : MrpSheet} {J Λ : Type} [Fintype J] [Fintype Λ]
    (t : Test C J) (X : C.Stack Λ) (π : Λ → Equiv.Perm J)
    (r : Record J) (Y : C.Stack Λ) (S : C.Slice) : Prop where
  valid : MrpSheet.Slice.Valid C S
  host : S.host = C.mulOb t.Z X.total
  obj : S.obj = Y.total
  hi : MrpSheet.Slice.hi C S = t.recHi X π r
  lo : MrpSheet.Slice.lo C S = t.recLo X π r

/-- Choice of record grade stacks and slices (mirrors OAI MRP/Record/Statement.lean). -/
structure Display {C : MrpSheet} {J Λ : Type} [Fintype J] [Fintype Λ]
    (t : Test C J) (X : C.Stack Λ) (π : Λ → Equiv.Perm J) where
  Y : Record J → C.Stack Λ
  slice : Record J → C.Slice
  prev : Record J → C.Cut
  gradeFlag : ∀ r : Record J, C.Flag X.total → C.Flag (Y r).total

namespace Display

variable {C : MrpSheet} {J Λ : Type} [Fintype J] [Fintype Λ]
variable {t : Test C J} {X : C.Stack Λ} {π : Λ → Equiv.Perm J}

/-- Validity of a record display. -/
structure Valid (d : Display t X π) : Prop where
  test : t.Valid
  shows_at (r : Record J) : t.Shows X π r (d.Y r) (d.slice r)

/-- Grade an outer cut through record `r`. -/
def gradeCut (d : Display t X π) (r : Record J) (U : C.Cut) : C.Cut :=
  letI := C.lat
  MrpSheet.Slice.push C (d.slice r) (d.prev r ⊔ C.mulCut (C.full t.Z) U)

/-- Resulting permutation-labeled object after record grading. -/
def result (d : Display t X π) (r : Record J) {I : Type} [Fintype I]
    (τ : Λ → Equiv.Perm I) (F : C.Flag X.total) : PermObj C Λ I :=
  { X := d.Y r
    π := τ
    F := d.gradeFlag r F
    dispersion := 0
    GoodWidth := fun _ _ _ => True }

/-- Sector-compatible core cuts splitting each record interval (MRP/Record/Core.lean). -/
structure Cores (d : Display t X π) (U : Record J → C.Cut) : Prop where
  span (r : Record J) :
    letI := C.lat
    U r ⊔ t.recLo X π r = t.recHi X π r
  length (r : Record J) : C.lenCut (U r) = C.rk (d.Y r).total
  stable (r : Record J) (s : Λ) :
    @LE.le C.Cut C.lat.toLE
      (C.mapCut (C.mulArr (C.idArr t.Z) (C.comp (X.inc s) (X.pr s))) (U r)) (U r)

/-- Precision bounds for a record display (mirrors OAI MRP/Record/Statement.lean). -/
structure Accurate (d : Display t X π) (F : C.Flag X.total) (δ : ℝ) : Prop where
  sum_len_bound :
    ∀ (z : Record J → ℝ) {K : ℝ}, 0 ≤ K →
      (∀ s, ∑' r, t.mass (π s) r * z r = 0) →
      (∀ s, ∑' r, t.mass (π s) r * (z r) ^ 2 ≤ K ^ 2 * C.rk t.Z) →
      |∑' r, z r * C.lenCut (d.gradeCut r (F.atCut 0))| ≤ δ * K * (C.rk t.Z * C.rk X.total)

/-- Unconditional grading laws for a display. -/
structure Laws (d : Display t X π) : Prop where
  rank_part (r : Record J) (s : Λ) : C.rk ((d.Y r).part s) = t.mass (π s) r * C.rk (X.part s)
  sum_rank : ∑' r, C.rk (d.Y r).total = C.rk t.Z * C.rk X.total
  sum_len_gradeCut {U : C.Cut} (h : @LE.le C.Cut C.lat.toLE U (C.full X.total)) :
    ∑' r, C.lenCut (d.gradeCut r U) = C.rk t.Z * C.lenCut U
  atCut (r : Record J) (F : C.Flag X.total) (a : ℝ) :
    (d.gradeFlag r F).atCut a = d.gradeCut r (F.atCut a)

end Display

/-- Record selection predicate (mirrors OAI MRP/Record/Selection.lean def Selects). -/
def Selects (K γ K' γ' κ : ℝ) : Prop :=
  ∀ (C : MrpSheet), C.Ab → C.Tensor → C.Rectangle → C.Biexact →
    C.Length → C.Complete → C.ProductLength →
    ∀ {J Λ I : Type} [Fintype J] [Fintype Λ] [Fintype I] [DecidableEq I] [Nonempty I]
      {n : ℕ} {t : Test C J} {P : PermObj C Λ I} {π : Λ → Equiv.Perm J}
      {d : Display t P.X π} {ε : ℝ} {cost : Record J → ℝ},
      0 < n → P.GoodWidth K γ n → 0 < C.rk t.Z → d.Valid →
      d.Accurate P.F (ε * Real.sqrt n) → ε ≤ κ →
      (∀ r, 0 ≤ cost r) → ∑' r, cost r ≤ κ * (C.rk t.Z * C.rk P.X.total) →
        ∃ r, (d.result r P.π P.F).GoodWidth K' γ' n ∧ cost r ≤ C.rk (d.Y r).total

/-- Unconditional record display laws stage (MRP/Record/{Laws,Grid,Budget,Close,Double,Toll}.lean). -/
class RecordLaws : Prop where
  exists_display (C : MrpSheet) :
    C.Ab → C.Tensor → C.Rectangle → C.Biexact → C.Length → C.Complete → C.ProductLength →
    ∀ {J Λ : Type} [Fintype J] [Fintype Λ]
      (t : Test C J) (X : C.Stack Λ) (π : Λ → Equiv.Perm J),
      t.Valid → ∃ d : Display t X π, d.Valid ∧ d.Laws

/-- Core-cut splitting realization stage (MRP/Record/{Core,Basis,Control,Test}.lean). -/
class RecordCoresLaws : Prop where
  grid_exists (C : MrpSheet) :
    C.Tensor → C.Rectangle → C.Length → C.Reg → C.ProductLength → C.Complete → C.PureRects →
    ∀ {J Λ : Type} [Fintype J] [Fintype Λ]
      {t : Test C J} {X : C.Stack Λ} {π : Λ → Equiv.Perm J}
      (d : Display t X π) (U : Record J → C.Cut),
      d.Valid → d.Cores U →
        ∃ g : C.Stack (Record J), ∀ r, C.im (g.inc r) = U r

/-- Main record selection milestone (mirrors OAI MRP/Record/Selection.lean class RecordSelection). -/
class RecordSelection : Prop where
  selects {K γ : ℝ} (hK : 1 ≤ K) (hγ : 0 < γ) :
    ∃ K' ≥ K, ∃ γ' > 0, ∃ κ > 0, Selects K γ K' γ' κ

end Conjectures.Bsd.MegaEcMrp.MRP
