import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC11c13
import Conjectures.Bsd.ClosurePenSteps
import Conjectures.Bsd.ClosureExportRadcomC06Ext13
import Conjectures.Bsd.ClosureC07KernelTheory.SheetOps

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   lean/OAI/NumberTheory/BSD/RADCOM/Pencil/Cut/{MonoBin,Rank,Doubling}.lean
   and C13/Match/Plan.lean. Matrix calculations use the PenWalk arguments
   from Conjectures.Bsd.ClosurePenSteps by qubyyang, and the interior
   lemma is adapted from Conjectures.Bsd.ClosureC13MixedDomLower at 59069df5e.
   Here expansion is relative to a nested pair of cuts. The small-rank
   argument uses interpolation on coordinate axes and a weighted bound. -/

noncomputable section
namespace Conjectures.Bsd.StepComparison
open SeedC03 SeedC03.Sheet SeedC03.HeckeWeil.AR RadcomC11C13 RadcomC11C13.Match
open SeedC06 SeedC10C13.C13
open ClosureC07KernelAux
open Filter Set Topology
open scoped Classical Quaternion

/- Relative length expansion for commuting pairs, using successive inverse images. -/

section
variable {C : Sheet} {ℓ : C.LocLen}

theorem diffBound (f : C.Arr) {U V Y : C.Cut}
    (hu : ℓ.Local U) (hs : U ≤ f.src.full) (hy : ℓ.Local Y)
    (h : f.map U ≤ Y) (hv : V ≤ Y) :
    ℓ U - ℓ (U ⊓ f.comap V) ≤ ℓ Y - ℓ V := by
  have h1 := ℓ.map f hu hs
  have h2 := ℓ.map f hu.inf_left (inf_le_left.trans hs : U ⊓ f.comap V ≤ f.src.full)
  rw [Arr.map_inf_comap, inf_assoc, inf_eq_right.mpr (f.ker_le_comap _)] at h2
  have h3 := ℓ.val (hu.map f) (hy.of_le hv)
  have h4 := ℓ.mono hy (sup_le h hv)
  linarith only [h1,h2,h3,h4]

structure Duo {ι : Type} (σ : ι → ι) (s t : ι → C.Arr) (U V : ι → C.Cut) : Prop where
  sub (i) : V i ≤ U i
  left (i) : U i ≤ (s i).src.full
  right (i) : U i ≤ (t i).src.full
  actS (i) : (s i).map (U i) ≤ U (σ i)
  actT (i) : (t i).map (U i) ≤ U (σ i)
  commute (i) : (s (σ i)).comp (t i) = (t (σ i)).comp (s i)
  small (i) : (t i).map (V i) ≤ V (σ i)
  detect (i) : (s i).comap (V (σ i)) ⊓ (t i).comap (V (σ i)) ≤ V i
end

section
namespace Duo
variable {C : Sheet} {ℓ : C.LocLen} {ι : Type} {σ : ι → ι}
    {s t : ι → C.Arr} {U V : ι → C.Cut}

def tower (σ : ι → ι) (s : ι → C.Arr) (U V : ι → C.Cut) : ℕ → ι → C.Cut
  | 0, i => V i
  | n+1, i => U i ⊓ (s i).comap (tower σ s U V n (σ i))

variable (p : Duo σ s t U V)
include p

theorem within (n : ℕ) (i : ι) : tower σ s U V n i ≤ U i := by
  cases n with
  | zero => exact p.sub i
  | succ n => exact inf_le_left

theorem preserve (n : ℕ) (i : ι) :
    (t i).map (tower σ s U V n i) ≤ tower σ s U V n (σ i) := by
  induction n generalizing i with
  | zero => exact p.small i
  | succ n ih =>
    apply Arr.map_le_iff.mpr
    intro x hx
    rw [tower] at hx ⊢
    have hy := Arr.map_le_iff.mp (p.actT i) x hx.1
    refine ⟨hy, Arr.mem_comap.mpr ⟨p.left _ hy, ?_⟩⟩
    have eq : s (σ i) (t i x) = t (σ i) (s i x) := Arr.congr_apply (p.commute i) x
    rw [eq]
    exact Arr.map_le_iff.mp (ih (σ i)) _ hx.2.2

theorem reflect (smallS : ∀ i, (s i).map (V i) ≤ V (σ i)) (n : ℕ) (i : ι) :
    tower σ s U V n i ⊓ (t i).comap (V (σ i)) ≤ V i := by
  induction n generalizing i with
  | zero => exact inf_le_left
  | succ n ih =>
    intro x hx
    have hx' := hx.1
    rw [tower] at hx'
    have h := p.left i hx'.1
    refine p.detect i ⟨Arr.mem_comap.mpr ⟨h, ih (σ i) ⟨hx'.2.2, ?_⟩⟩, hx.2⟩
    refine Arr.mem_comap.mpr ⟨p.right _ (Arr.map_le_iff.mp (p.actS i) _ hx'.1), ?_⟩
    have eq : s (σ i) (t i x) = t (σ i) (s i x) := Arr.congr_apply (p.commute i) x
    rw [← eq]
    exact Arr.map_le_iff.mp (smallS (σ i)) _ hx.2.2

theorem increase (smallS : ∀ i, (s i).map (V i) ≤ V (σ i))
    (loc : ∀ i, ℓ.Local (U i)) (i : ι) :
    ℓ (U i) - ℓ (V i) ≤ ℓ (U (σ i)) - ℓ (V (σ i)) := by
  let d := (ℓ (U i) - ℓ (V i)) - (ℓ (U (σ i)) - ℓ (V (σ i)))
  have many (n : ℕ) : (n : ℝ) * d + ℓ (V i) ≤ ℓ (tower σ s U V n i) := by
    induction n with
    | zero => simp [tower]
    | succ n ih =>
      have stepS := diffBound (s i) (loc i) (p.left i) (loc _) (p.actS i) (p.within n (σ i))
      have a := ℓ.mono ((loc i).of_le (p.sub _)) (p.reflect smallS n i)
      have b := diffBound (t i) ((loc i).of_le (p.within n i))
        ((p.within n i).trans (p.right i))
        ((loc _).of_le (sup_le (p.within n (σ i)) (p.sub (σ i))))
        ((p.preserve n i).trans le_sup_left) le_sup_right
      rw [tower, Nat.cast_succ]
      have subK (n : ℕ) (j : ι) : V j ≤ tower σ s U V n j := by
        induction n generalizing j with
        | zero => exact le_rfl
        | succ n ih =>
          rw [tower]
          exact le_inf (p.sub j) (Arr.map_le_iff_le_comap ((p.sub _).trans (p.left _)) |>.mp
            ((smallS j).trans (ih _)))
      rw [sup_eq_left.mpr (subK n (σ i))] at b
      dsimp [d] at ih ⊢
      linarith only [a,b,stepS,ih]
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt ((ℓ (U i) - ℓ (V i)) / d)
  have ht := (div_lt_iff₀ (show 0 < d from sub_pos.mpr h)).mp hn
  linarith only [ht,many n,ℓ.mono (loc i) (p.within n i)]
end Duo
end

/- Widths and quadratic forms. The elementary calculations follow PenWalk. -/

section
section
variable {S T : Finset ℕ} {A B : HMat ℕ}

theorem onRows (h : A.mat.Rows S) : A.On S :=
  ⟨h, by simpa only [HMat.mat_adj] using h.adj⟩

theorem widen (h : A.Width T) (hs : T ⊆ S) : A.Width S :=
  ⟨h.allowed, onRows (h.on.1.mono hs)⟩

theorem widthSub (ha : A.Width S) (hb : B.Width S) : (A - B).Width S := by
  have f : A.mat.Allowed := ha.allowed
  have g : B.mat.Allowed := hb.allowed
  refine ⟨⟨?_, ?_⟩, onRows ?_⟩
  · intro i j h
    by_contra hn
    apply h
    rw [HMat.mat_sub, QMat.sub_apply, f.eq_zero hn, g.eq_zero hn, sub_self]
  · intro i j
    rw [HMat.mat_sub, QMat.sub_apply]
    exact sub_mem (f.mem i j) (g.mem i j)
  · intro i j h
    by_contra hn
    apply h
    rw [HMat.mat_sub, QMat.sub_apply, ha.on.1.eq_zero hn, hb.on.1.eq_zero hn, sub_self]

theorem widthScale (ha : A.Width S) (r : ℚ) : ((r : ℝ) • A).Width S := by
  have f : A.mat.Allowed := ha.allowed
  refine ⟨⟨?_, ?_⟩, onRows (ha.on.1.smul _)⟩
  · intro i j h
    apply f.color (i := i) (j := j)
    intro he
    apply h
    rw [HMat.mat_smul, QMat.smul_apply, he, smul_zero]
  · intro i j
    rw [HMat.mat_smul, QMat.smul_apply, ← Quaternion.coe_mul_eq_smul,
      Quaternion.coe_ratCast]
    exact mul_mem (SubfieldClass.ratCast_mem _ _) (f.mem i j)

theorem widthAdd (ha : A.Width S) (hb : B.Width S) : (A + B).Width S := by
  simpa using widthSub ha (widthScale hb (-1))

theorem trUnit (z : QMat Unit Unit) : z.tr = (z () ()).re := by
  simp [QMat.tr_fintype]

theorem prodUnit {ι κ : Type} (u : QCol ι) (v : QRow κ) (i : ι) (j : κ) :
    (u * v) i j = u i () * v () j := by
  simp [QMat.mul_apply_fintype]

theorem expandQuad (ha : A.On S) (x : QCol ℕ) :
    A.quad x = ∑ j ∈ S, ∑ i ∈ S, (star (x i ()) * A i j * x j ()).re := by
  rw [HMat.quad, trUnit, QMat.mul_apply_of_cols (ha.2.mul x.adj), QMat.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [QMat.mul_apply_of_rows _ ha.1, Finset.sum_mul, QMat.re_sum]
  simp only [QMat.adj_apply]

theorem diagQuad (S : Finset ℕ) (x : QCol ℕ) :
    (HMat.diagId S).quad x = ∑ i ∈ S, ‖x i ()‖ ^ 2 := by
  have h : (HMat.diagId S).On S := by
    apply onRows
    intro i j hn
    by_contra hi
    exact hn (by simp [QMat.diagId_apply, hi])
  rw [expandQuad h]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_eq_single_of_mem j hj]
  · rw [HMat.mat_diagId, QMat.diagId_apply, ite_eq_left ⟨hj, rfl⟩, mul_one,
      Quaternion.star_mul_self, Quaternion.re_coe, Quaternion.normSq_eq_norm_mul_self, sq]
  · intro i _ hij
    simp [QMat.diagId_apply, hij]

theorem sqForm (u : QRow ℕ) (x : QCol ℕ) :
    u.sq.quad x = ((u * x).adj * (u * x)).tr := by
  simp only [HMat.quad, HMat.mat_sq, QMat.adj_mul, QMat.mul_assoc]

theorem sqValue (u : QRow ℕ) (x : QCol ℕ) :
    u.sq.quad x = Quaternion.normSq ((u * x) () ()) := by
  rw [sqForm, trUnit, prodUnit, QMat.adj_apply, Quaternion.star_mul_self,
    Quaternion.re_coe]

theorem sqWidth {u : QRow ℕ} {c : Color} (hu : u.Ray c)
    (hs : u.Cols S) : u.sq.Width S := by
  have val (i j : ℕ) : u.sq i j = star (u () i) * u () j := by
    rw [HMat.mat_sq, prodUnit, QMat.adj_apply]
  refine ⟨⟨?_, ?_⟩, onRows (hs.adj.mul u)⟩
  · intro i j h
    rw [val] at h
    have hi : c = color i := hu.color (star_ne_zero.mp (left_ne_zero_of_mul h))
    exact hi.symm.trans (hu.color (right_ne_zero_of_mul h))
  · intro i j
    rw [val]
    by_cases hi : u () i = 0
    · rw [hi, star_zero, zero_mul]
      exact zero_mem _
    · have hc : c = color i := hu.color hi
      rw [← hc]
      exact mul_mem (star_mem (hu.mem () i)) (hu.mem () j)


theorem sqPos (u : QRow ℕ) : 0 ≤ u.sq := by
  apply HMat.nonneg_iff.mpr
  intro x
  rw [sqValue, Quaternion.normSq_eq_norm_mul_self]
  positivity

theorem rowSupport {w : QRow ℕ} {c : ℚ} (hc : 0 < c)
    (ho : ((c : ℝ) • w.sq).On S) : w.Cols S := by
  intro i j h
  cases i
  apply ho.1 (i := j) (j := j)
  rw [HMat.mat_smul, QMat.smul_apply, HMat.mat_sq, prodUnit, QMat.adj_apply]
  exact smul_ne_zero (by exact_mod_cast hc.ne') (mul_ne_zero (star_ne_zero.mpr h) h)

theorem stepPos (hs : A.Step) : 0 ≤ A := by
  obtain ⟨_, w, c, _, hc, rfl⟩ := hs
  exact smul_nonneg (by positivity) (sqPos w)

theorem stepWidth (hs : A.Step) (ho : A.On S) : A.Width S := by
  obtain ⟨_, w, c, hw, hc, rfl⟩ := hs
  exact widthScale (sqWidth hw (rowSupport hc ho)) _

end
end

/- Monotonicity for stable cuts and their quotients. -/

section
variable {T : Tower} {C : Sheet} {F : Pen T C} {ℓ : C.LocLen}
    {u v d : HMat ℕ} {s t : T.A}

def LocalOn (F : Pen T C) (ℓ : C.LocLen) : Prop :=
  ∀ ⦃a⦄, a ∈ F.dom → ℓ.Local (F.obj a).full

theorem more (hf : PenExt.Lex F) (hu : u ∈ F.dom)
    (ho : d.On F.supp) (hd : d.Step) : u + d ∈ F.dom :=
  hf.upper hu (widthAdd (hf.width hu) (stepWidth hd ho)) (le_add_of_nonneg_right (stepPos hd))

theorem zeroLex (hf : PenExt.Lex F) : PenExt.LexCut F (fun _ => ⊥) := by
  refine ⟨⟨fun _ => bot_le, fun _ _ _ => by rw [Arr.map_bot]⟩, ?_⟩
  intro a b p q ha hab hb hp
  have ho : b.On F.supp := by simpa using (widthSub (hf.width hab) (hf.width ha)).on
  have h := (hf.lexAt ha ho hb hp).mono
  intro x hx
  apply Cut.mem_bot.mpr
  apply Arr.mono_iff.mp h hx.1.1
  have w : (F.map a (a+b) p).src = (F.map a (a+b) q).src := by simp
  rw [Pen.col, Arr.pair_apply w, Cut.mem_bot.mp hx.1.2, Cut.mem_bot.mp hx.2.2, Ob.zip_zero_zero]

theorem fullStable (F : Pen T C) : PenExt.Stable F (fun a => (F.obj a).full) := by
  refine ⟨fun _ => le_rfl, ?_⟩
  intro a b p _ _ _
  simpa using (F.map a b p).map_le_full (F.obj a).full

variable {U V : HMat ℕ → C.Cut}

theorem incOne (hf : PenExt.Lex F) (hl : LocalOn F ℓ)
    (hU : PenExt.Stable F U) (hV : PenExt.LexCut F V) (sub : ∀ ⦃a⦄, a ∈ F.dom → V a ≤ U a)
    (hu : u ∈ F.dom) (ho : d.On F.supp) (hd : d.Step) (hp : T.Pencil d s t) :
    ℓ (U u) - ℓ (V u) ≤ ℓ (U (u+d)) - ℓ (V (u+d)) := by
  let σ : F.dom → F.dom := fun i => ⟨i.val + d, more hf i.property ho hd⟩
  let a (p : T.A) (i : F.dom) := F.map i.val (σ i).val p
  have hs (i : F.dom) : s ∈ T.H ((σ i).val - i.val) := by simpa [σ] using hp.left
  have ht (i : F.dom) : t ∈ T.H ((σ i).val - i.val) := by simpa [σ] using hp.right
  have P : Duo σ (a s) (a t) (fun i => U i.val) (fun i => V i.val) := by
    refine ⟨fun i => sub i.property, fun i => by simpa [a] using hU.le i.property,
      fun i => by simpa [a] using hU.le i.property,
      fun i => hU.action i.property (σ i).property (hs i),
      fun i => hU.action i.property (σ i).property (ht i), ?_,
      fun i => hV.action i.property (σ i).property (ht i),
      fun i => hV.detect i.property (σ i).property hd hp⟩
    intro i
    dsimp only [a]
    rw [hf.map_comp i.property (σ i).property (σ (σ i)).property (ht i) (hs (σ i)),
        hf.map_comp i.property (σ i).property (σ (σ i)).property (hs i) (ht (σ i)), mul_comm]
  exact P.increase (fun i => hV.action i.property (σ i).property (hs i))
    (fun i => (hl i.property).of_le (hU.le i.property)) ⟨u,hu⟩
end

section
variable {T : Tower} {C : Sheet} {F : Pen T C} {ℓ : C.LocLen}
    {u v d : HMat ℕ} {s t : T.A}

variable [T.Laws] {U V : HMat ℕ → C.Cut}

theorem inc (hf : PenExt.Lex F) (hl : LocalOn F ℓ)
    (hU : PenExt.Stable F U) (hV : PenExt.LexCut F V) (sub : ∀ ⦃a⦄, a ∈ F.dom → V a ≤ U a) :
    MonotoneOn (fun a => ℓ (U a) - ℓ (V a)) F.dom := by
  intro a ha b hb hab
  refine ClosurePenSteps.walk (hf.width ha) (hf.width hb) hab (q := 1) zero_lt_one
    (P := fun x => ℓ (U a) - ℓ (V a) ≤ ℓ (U x) - ℓ (V x)) le_rfl ?_
  intro x e hx ho he _ le _ ih
  obtain ⟨p, q, hp⟩ := Tower.Laws.exists_pencil (T := T) he
  exact ih.trans (incOne hf hl hU hV sub (hf.upper ha hx le) ho he hp)

theorem stableMon (hf : PenExt.Lex F) (hl : LocalOn F ℓ)
    (hU : PenExt.Stable F U) :
    MonotoneOn (fun a => ℓ (U a)) F.dom := by
  simpa only [LocLen.eval_bot, sub_zero] using inc hf hl hU (zeroLex hf) (fun _ _ => bot_le)

theorem rankMon (hf : PenExt.Lex F) (hl : LocalOn F ℓ) :
    MonotoneOn (fun a => ℓ.obj (F.obj a)) F.dom :=
  stableMon hf hl (fullStable F)

theorem coMon (hf : PenExt.Lex F) (hl : LocalOn F ℓ)
    (hV : PenExt.LexCut F V) :
    MonotoneOn (fun a => ℓ.obj (F.obj a) - ℓ (V a)) F.dom :=
  inc hf hl (fullStable F) hV (fun _ h => hV.le h)

theorem kerFamily (hf : PenExt.Lex F) (ho : d.On F.supp) (hd : d.Step)
    (hs : s ∈ T.H d) :
    PenExt.Stable F (fun a => (F.map a (a+d) s).ker) := by
  refine ⟨?_, ?_⟩
  · intro a _
    simpa using (F.map a (a+d) s).ker_le_full
  intro a b p ha hb hp
  apply Arr.map_le_iff.mpr
  intro x hx
  refine Arr.mem_ker.mpr ⟨by simpa using (F.map a b p).apply_mem x, ?_⟩
  have eq : (F.map b (b+d) s).comp (F.map a b p) =
      (F.map (a+d) (b+d) p).comp (F.map a (a+d) s) := by
    rw [hf.map_comp ha hb (more hf hb ho hd) hp (by simpa using hs),
        hf.map_comp ha (more hf ha ho hd) (more hf hb ho hd) (by simpa using hs)
          (by simpa using hp), mul_comm]
  rw [← Arr.comp_apply, eq, Arr.comp_apply, (Arr.mem_ker.mp hx).2, map_zero]
end

/- Translation of the kernel along the pencil direction. -/

section
variable {T : Tower} {C : Sheet} {F : Pen T C} {ℓ : C.LocLen}
    {u v d : HMat ℕ} {s t : T.A}

theorem kerLift (h : PenExt.LexAt F u d s t) :
    (F.map (u+d) (u+d+d) s).ker ≤ (F.map u (u+d) t).map (F.map u (u+d) s).ker := by
  intro y hy
  have hy' : y ∈ (F.obj (u+d)).full := by
    simpa only [Pen.src_map] using (Arr.mem_ker.mp hy).1
  let Y := F.obj (u+d)
  have hz : Y.zip Y 0 y ∈ (F.row u d s t).ker := by
    apply Arr.mem_ker.mpr
    constructor
    · rw [Pen.row, src_copair, Arr.src_neg, Pen.src_map, Pen.src_map]
      exact Ob.zip_mem ..
    · rw [Pen.row, copair_apply (by simp [Arr.tgt_neg]), Arr.src_neg, Pen.src_map, Pen.src_map,
        Ob.fst_zip, Ob.snd_zip, Ob.id_apply hy', map_zero, map_zero, (Arr.mem_ker.mp hy).2, add_zero]
  rw [← h.exact.eq, Arr.mem_im] at hz
  obtain ⟨x,hx,he⟩ := hz
  rw [Pen.col, Arr.pair_apply (by simp), Pen.tgt_map, Pen.tgt_map] at he
  have hs := congrArg (fun z => Y.fst Y z) he
  have ht := congrArg (fun z => Y.snd Y z) he
  dsimp only [Y] at hs ht
  rw [Ob.fst_zip, Ob.fst_zip, Arr.id_apply_apply (by simp), map_zero] at hs
  rw [Ob.snd_zip, Ob.snd_zip, Arr.id_apply_apply (by simp), Ob.id_apply hy'] at ht
  exact Arr.mem_map.mpr ⟨x,Arr.mem_ker.mpr ⟨hx,hs⟩,ht⟩

theorem mapSmaller {f : C.Arr} {X : C.Cut} (hx : ℓ.Local X)
    (hs : X ≤ f.src.full) : ℓ (f.map X) ≤ ℓ X := by
  linarith only [ℓ.map f hx hs, ℓ.nonneg (hx.inf_left (V := f.ker))]

theorem shiftBound (hf : PenExt.Lex F) (hl : LocalOn F ℓ)
    (ho : d.On F.supp) (hd : d.Step) (hp : T.Pencil d s t)
    (hu : u ∈ F.dom) :
    ℓ (F.map (u+d) (u+d+d) s).ker ≤ ℓ (F.map u (u+d) s).ker := by
  have le : (F.map u (u+d) s).ker ≤ (F.obj u).full := by
    simpa using (F.map u (u+d) s).ker_le_full
  have a := (hl hu).of_le le
  exact (ℓ.mono (a.map _) (kerLift (hf.lexAt hu ho hd hp))).trans
    (mapSmaller a (by simpa using le))
end

section
variable {T : Tower} {C : Sheet} {F : Pen T C} {ℓ : C.LocLen}
    {u v d : HMat ℕ} {s t : T.A}

theorem lenIm {f : C.Arr} (hl : ℓ.Local f.src.full) :
    ℓ f.im + ℓ f.ker = ℓ.obj f.src := by
  have h := ℓ.map f hl le_rfl
  rwa [Arr.map_full rfl, inf_eq_right.mpr f.ker_le_full] at h

theorem monoIm {f : C.Arr} (hl : ℓ.Local f.src.full) (hm : f.Mono) :
    ℓ f.im = ℓ.obj f.src := by
  simpa only [show f.ker = ⊥ from hm, LocLen.eval_bot, add_zero] using lenIm (f := f) hl

theorem shortSum {f g : C.Arr} (ex : ShortExact f g)
    (ha : ℓ.Local f.src.full) (hb : ℓ.Local g.src.full) :
    ℓ.obj g.tgt + ℓ.obj f.src = ℓ.obj g.src := by
  have h := lenIm (f := g) hb
  rwa [ex.epi, ← ex.eq, monoIm ha ex.mono] at h

theorem localPlus {X Y : C.Ob} (hx : ℓ.Local X.full) (hy : ℓ.Local Y.full) :
    ℓ.Local (X.plus Y).full := by
  rw [← Ob.sup_im_inl_inr]
  exact (hx.map (X.inl Y)).sup (hy.map (X.inr Y))

theorem objPlus {X Y : C.Ob} (hx : ℓ.Local X.full) (hy : ℓ.Local Y.full) :
    ℓ.obj (X.plus Y) = ℓ.obj X + ℓ.obj Y :=
  (shortSum (f := X.inr Y) Ob.shortExact_inr_fst hy (localPlus hx hy)).symm

theorem affine [T.Laws] (hf : PenExt.Ex F) (hl : LocalOn F ℓ)
    (hu : u ∈ F.dom) (ho : d.On F.supp) (hd : d.Step) :
    ℓ.obj (F.obj (u+d+d)) + ℓ.obj (F.obj u) = 2 * ℓ.obj (F.obj (u+d)) := by
  obtain ⟨a,b,hp⟩ := Tower.Laws.exists_pencil (T := T) hd
  have h := hf.lexAt hu ho hd hp
  have ex : ShortExact (F.col u d a b) (F.row u d a b) := ⟨h.exact,h.mono,hf.epi hu ho hd hp⟩
  have hb := hl (more hf.toLex hu ho hd)
  have f := pair_on (F.map_on u (u+d) a) (F.map_on u (u+d) b)
  have g := copair_on (F.map_on (u+d) (u+d+d) b).neg (F.map_on (u+d) (u+d+d) a)
  have h' := shortSum (ℓ := ℓ) ex (by rw [Pen.col,f.src]; exact hl hu)
    (by rw [Pen.row,g.src]; exact localPlus hb hb)
  rw [Pen.row,Pen.col,f.src,g.src,g.tgt,objPlus hb hb, ← two_mul] at h'
  exact h'
end

/- A quantitative interior point in a mixed domain. -/

section
theorem lowerMixed : (∀ {m u : Finset ℕ} {T A : Conjectures.Bsd.SeedC03.HMat ℕ}
    (ha : A ∈ Conjectures.Bsd.SeedC10C13.C13.mixedDom m u T), ∃ q : ℚ, 0 < q ∧ A - q • Conjectures.Bsd.SeedC03.HMat.diagId (m ∪ u) ∈
      Conjectures.Bsd.SeedC10C13.C13.mixedDom m u T) := by
  intro m u T A ha
  classical
  let D := HMat.diagId (m ∪ u)
  have width (q : ℚ) : (A - q • D).Width (m ∪ u) := by
    have he (i j : ℕ) : (A - q • D).mat i j =
        A.mat i j - if i ∈ m ∪ u ∧ i = j then (q : Quaternion ℝ) else 0 := by
      simp only [D, HMat.mat_sub, HMat.mat_rat_smul, HMat.mat_diagId, QMat.sub_apply,
        QMat.rat_smul_apply, QMat.diagId_apply]
      split <;> simp [Rat.smul_def]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro i j h
      by_cases hij : i = j
      · rw [hij]
      apply ha.1.allowed.mat.color
      rw [he, ite_eq_right (fun e => hij e.2), sub_zero] at h
      exact h
    · intro i j
      rw [he]
      apply sub_mem (ha.1.allowed.mat.mem i j)
      split
      · exact SubfieldClass.ratCast_mem _ _
      · exact zero_mem _
    · intro i j h
      by_contra hi
      rw [he, ha.1.on.1.eq_zero hi, ite_eq_right (fun e => hi e.1), sub_zero] at h
      exact h rfl
    · intro i j h
      by_contra hj
      rw [he, ha.1.on.2.eq_zero hj, ite_eq_right (fun e : i ∈ m ∪ u ∧ i = j => hj (e.2 ▸ e.1)), sub_zero] at h
      exact h rfl
  let E := ↥m → Quaternion ℝ
  let inc : E → QCol ℕ := fun v => QMat.of (fun i _ => if h : i ∈ m then v ⟨i,h⟩ else 0)
    ⟨m, Finset.univ, by
      intro i j h
      exact ⟨by by_contra hi; simp [hi] at h, Finset.mem_univ _⟩⟩
  have rows (v : E) : (inc v).Rows m := by
    intro i j hn
    by_contra hi
    simp [inc, hi] at hn
  have cont (B : HMat ℕ) : Continuous (fun v : E => B.quad (inc v)) := by
    have hc (i : ℕ) : Continuous (fun v : E => inc v i ()) := by
      by_cases hi : i ∈ m
      · simpa [inc, hi] using (continuous_apply (⟨i,hi⟩ : ↥m) :
          Continuous (fun v : E => v ⟨i,hi⟩))
      · simp [inc, hi, continuous_const]
    have form (v : E) : B.quad (inc v) =
        (∑ j ∈ m, (∑ i ∈ m, star (inc v i ()) * B.mat i j) * inc v j ()).re := by
      rw [HMat.quad, QMat.tr_fintype, Fintype.sum_unique]
      change (((inc v).adj * B.mat * inc v).toMatrix () ()).re = _
      rw [QMat.mul_apply_of_rows _ (rows v)]
      simp_rw [QMat.mul_apply_of_cols (rows v).adj, QMat.adj_apply]
    simp_rw [form]
    apply Quaternion.continuous_re.comp
    exact continuous_finsetSum _ fun j _ => Continuous.mul
      (continuous_finsetSum _ fun i _ => (hc i).star.mul continuous_const) (hc j)
  have scale (B : HMat ℕ) (r : ℝ) (x : QCol ℕ) :
      B.quad (r • x) = r * (r * B.quad x) := by
    simp [HMat.quad]
  let S := Metric.sphere (0 : E) 1
  have pos (v : E) (hv : v ∈ S) : 0 < (A - T).quad (inc v) := by
    apply ha.2 (rows v)
    intro h
    have hz : v = 0 := by
      funext i
      have e := congrArg (fun x : QCol ℕ => x i.val ()) h
      change v i = (0 : Quaternion ℝ)
      simpa [inc, i.property] using e
    simp [S, hz] at hv
  have hb := (isCompact_sphere (0 : E) 1).bddAbove_image
    ((cont D).continuousOn.div (cont (A - T)).continuousOn (fun v hv => (pos v hv).ne'))
  obtain ⟨K, hK⟩ := hb
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show (0:ℝ) < (max K 0 + 1)⁻¹ by positivity)
  refine ⟨q, by exact_mod_cast hq, width q, ?_⟩
  intro x hx hn
  let v : E := fun i => x i.val ()
  have hinc : inc v = x := by
    apply QMat.ext
    intro i j
    cases j
    by_cases hi : i ∈ m
    · simp [inc, v, hi]
    · simp [inc, hi, hx.eq_zero hi]
  have hv : v ≠ 0 := by
    intro e
    apply hn
    rw [← hinc, e]
    exact QMat.ext fun i j => by simp [inc, E]
  have hr := norm_pos_iff.mpr hv
  let w : E := ‖v‖⁻¹ • v
  have hw : w ∈ S := by
    simp [S, w, norm_smul, hr.ne']
  have hp := pos w hw
  have hk : D.quad (inc w) / (A - T).quad (inc w) ≤ K :=
    hK (Set.mem_image_of_mem _ hw)
  have hmul : (q : ℝ) * D.quad (inc w) < (A - T).quad (inc w) := by
    have h1 : (q : ℝ) * (D.quad (inc w) / (A - T).quad (inc w)) < 1 := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hk.trans (le_max_left K 0)) hq.le) ?_
      exact lt_trans (mul_lt_mul_of_pos_left (lt_add_one (max K 0)) hq)
        ((lt_div_iff₀ (by positivity : 0 < max K 0 + 1)).mp (by simpa using hq'))
    rwa [← mul_div_assoc, div_lt_one hp] at h1
  have ew : inc w = ‖v‖⁻¹ • x := by
    conv_rhs => rw [← hinc]
    apply QMat.ext
    intro i j
    by_cases hi : i ∈ m <;> simp [inc, w, hi] <;> rfl
  rw [ew, scale, scale, ← mul_assoc, mul_comm (q : ℝ), mul_assoc, ← mul_assoc (q : ℝ),
    mul_comm (q : ℝ), mul_assoc] at hmul
  have hf := lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left hmul (by positivity)) (by positivity)
  rw [sub_right_comm, HMat.sub_quad, ← Rat.cast_smul_eq_qsmul ℝ, HMat.smul_quad]
  exact sub_pos.mpr hf
end

section
variable {T : Tower} {C : Sheet} {F : Pen T C} {ℓ : C.LocLen}
    {u v d : HMat ℕ} {s t : T.A}

theorem kerCompare [T.Laws] (hf : PenExt.Lex F) (hl : LocalOn F ℓ)
    (ho : d.On F.supp) (hd : d.Step) (hp : T.Pencil d s t)
    (hu : u ∈ F.dom) (hv : v ∈ F.dom)
    (n : ℕ) (h : u ≤ v + n • d) :
    ℓ (F.map u (u+d) s).ker ≤ ℓ.obj (F.obj v) := by
  let G := fun a => (F.map a (a+d) s).ker
  have hk := kerFamily hf ho hd hp.left
  have aux (j : ℕ) :
      v + j • d ∈ F.dom ∧ ℓ (G (v + j • d)) ≤ ℓ (G v) := by
    induction j with
    | zero => simpa using hv
    | succ j ih =>
      rw [succ_nsmul, ← add_assoc]
      exact ⟨more hf ih.1 ho hd, (shiftBound hf hl ho hd hp ih.1).trans ih.2⟩
  exact (stableMon hf hl hk hu (aux n).1 h).trans ((aux n).2.trans (ℓ.mono (hl hv) (hk.le hv)))

theorem isMonoOfSmall [T.Laws] [ℓ.Strict] (hf : PenExt.Lex F) (hl : LocalOn F ℓ)
    (ho : d.On F.supp) (hd : d.Step) (hp : T.Pencil d s t)
    (hu : u ∈ F.dom) (h : ∀ ε : ℝ, 0 < ε → ∃ v ∈ F.dom, ℓ.obj (F.obj v) < ε ∧
        ∃ n : ℕ, u ≤ v + n • d) :
    (F.map u (u+d) s).Mono := by
  by_contra hne
  have hk := kerFamily hf ho hd hp.left
  have he := LocLen.Strict.strict ((hl hu).of_le (hk.le hu)) (bot_lt_iff_ne_bot.mpr hne)
  rw [LocLen.eval_bot] at he
  obtain ⟨a,ha,ha',n,hn⟩ := h _ he
  exact ha'.not_ge (kerCompare hf hl ho hd hp hu ha n hn)
end

section
variable {m u S R : Finset ℕ} {i : ℕ} {A B D t : HMat ℕ}
open HMat

theorem diagWidth (h : R ⊆ S) : (diagId R).Width S := by
  refine widen (T := R) ⟨⟨?_, ?_⟩, onRows ?_⟩ h
  · intro i j hn
    rw [mat_diagId,QMat.diagId_apply] at hn
    split at hn
    · next he => rw [he.2]
    · contradiction
  · intro i j
    rw [mat_diagId,QMat.diagId_apply]
    split
    · exact one_mem _
    · exact zero_mem _
  · intro i j hn
    rw [mat_diagId,QMat.diagId_apply] at hn
    split at hn
    · next he => exact he.1
    · contradiction

theorem diagPos (S : Finset ℕ) : 0 ≤ diagId S := by
  refine nonneg_iff.mpr fun x => ?_
  rw [diagQuad]
  positivity

theorem diagMono (h : R ⊆ S) : diagId R ≤ diagId S := by
  refine HMat.le_iff.mpr fun x => ?_
  rw [diagQuad,diagQuad]
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => sq_nonneg _)

theorem diagUnion (h : Disjoint S R) : diagId (S ∪ R) = diagId S + diagId R := by
  apply HMat.ext
  apply QMat.ext
  intro i j
  rw [mat_add, QMat.add_apply, mat_diagId, mat_diagId, mat_diagId]
  by_cases hi : i ∈ S
  · have hr : i ∉ R := Finset.disjoint_left.mp h hi
    simp [QMat.diagId_apply,hi,hr]
  · simp [QMat.diagId_apply,hi]

theorem diagEmpty : diagId (∅ : Finset ℕ) = 0 := by
  apply HMat.ext
  apply QMat.ext
  intro i j
  simp [QMat.diagId_apply]

theorem diagInsert (h : i ∉ S) : diagId (insert i S) = diagId S + diagId {i} := by
  rw [← diagUnion (show Disjoint S {i} by simpa using h)]
  simp

theorem unitRay (i : ℕ) : (QMat.unitRow i).Ray (color i) := by
  constructor
  · intro a j h
    by_cases hj : j = i
    · rw [hj]
    · simp [QMat.unitRow,QMat.single_apply,hj] at h
  · intro a j
    rw [QMat.unitRow,QMat.single_apply]
    split
    · exact one_mem _
    · exact zero_mem _

theorem unitSq (i : ℕ) : (QMat.unitRow i).sq = diagId {i} := by
  apply HMat.ext
  apply QMat.ext
  intro j k
  rw [mat_sq, prodUnit, QMat.adj_apply, mat_diagId,QMat.diagId_apply]
  by_cases hj : j = i
  · subst j
    simp [QMat.unitRow,QMat.single_apply,eq_comm]
  · simp [QMat.unitRow,QMat.single_apply,hj]

theorem axis (i : ℕ) {q : ℚ} (hq : 0 < q) : ((q : ℝ) • diagId {i}).Step :=
  ⟨color i,QMat.unitRow i,q,unitRay i,hq,by rw [unitSq]⟩

theorem diagDef (m : Finset ℕ) : (diagId m).PosDefOn m := by
  intro x hx hne
  have ex : ∃ i, x i () ≠ 0 := by
    by_contra! h
    apply hne
    exact QMat.ext (fun i j => by cases j; exact h i)
  obtain ⟨i,hi⟩ := ex
  rw [diagQuad]
  exact lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi))
    (Finset.single_le_sum (f := fun j => ‖x j ()‖^2) (fun _ _ => sq_nonneg _) (hx hi))

theorem basePos {q : ℚ} (hq : 0 < q) : (q : ℝ) • diagId m ∈ mixedDom m u 0 := by
  refine ⟨widthScale (diagWidth Finset.subset_union_left) _, ?_⟩
  rw [sub_zero]
  intro x hx hne
  rw [smul_quad]
  exact mul_pos (by positivity) (diagDef m hx hne)
end

section
open HMat
variable {m u S R : Finset ℕ} {i : ℕ} {A B D t : HMat ℕ}

theorem mixedUpper (ha : A ∈ mixedDom m u t) (hw : B.Width (m ∪ u))
    (h : A ≤ B) : B ∈ mixedDom m u t := by
  refine ⟨hw, ?_⟩
  intro x hx hn
  exact lt_of_lt_of_le (ha.2 hx hn) (HMat.le_iff.mp (sub_le_sub h (le_refl t)) x)

theorem mixedAdd (ha : A ∈ mixedDom m u t) (hw : B.Width (m ∪ u))
    (h : 0 ≤ B) : A + B ∈ mixedDom m u t :=
  mixedUpper ha (widthAdd ha.1 hw) (le_add_of_nonneg_right h)

theorem domainMixed (m u : Finset ℕ) (t : HMat ℕ) :
    Pen.Domain (m ∪ u) (mixedDom m u t) := by
  refine ⟨⟨fun h => h.1⟩,fun ha hb h => mixedUpper ha hb h, ?_⟩
  intro a ha
  obtain ⟨q,hq,hm⟩ := lowerMixed ha
  exact ⟨q,hq,by rwa [Rat.cast_smul_eq_qsmul]⟩

def NullBlock (m : Finset ℕ) (D : HMat ℕ) : Prop := ∀ i ∈ m, ∀ j ∈ m, D i j = 0

theorem nullFrame (h : Match.Frame m u D) : NullBlock m D := by
  intro i hi j hj
  have e := congrArg (fun X : HMat ℕ => X i j) h.marker
  simpa [onSet,hi,hj] using e

theorem nullNegative (h : NullBlock m D) : NullBlock m (-D) := by
  intro i hi j hj
  rw [mat_neg,QMat.neg_apply,h i hi j hj,neg_zero]

theorem nullDiag (h : Disjoint m S) (p : ℝ) : NullBlock m (p • diagId S) := by
  intro i hi j _
  simp [QMat.diagId_apply,Finset.disjoint_left.mp h hi]

theorem nullEval (h : NullBlock m D) {x : QCol ℕ} (hx : x.Rows m) :
    D.quad x = 0 := by
  rw [quad,trUnit,QMat.mul_apply_of_rows _ hx]
  have he : ∑ j ∈ m, (x.adj * D.mat) () j * x j () = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [QMat.mul_apply_of_cols hx.adj]
    simp only [Finset.sum_congr rfl (show ∀ i ∈ m, x.adj () i * D.mat i j = 0 from
      fun i hi => by rw [h i hi j hj,mul_zero]),Finset.sum_const_zero,zero_mul]
  rw [he, Quaternion.re_zero]

theorem twist (ha : A ∈ mixedDom m u t) (hw : D.Width (m ∪ u))
    (h : NullBlock m D) : A + D ∈ mixedDom m u t := by
  refine ⟨widthAdd ha.1 hw,?_⟩
  intro x hx hn
  rw [add_sub_right_comm,add_quad,nullEval h hx,add_zero]
  exact ha.2 hx hn
end

/- The exact pencil gives affine growth in each coordinate direction. -/

section
open HMat
variable {m u S R : Finset ℕ} {i : ℕ} {A B D t : HMat ℕ}

variable {r : HMat ℕ → ℝ}

structure Growth (m u : Finset ℕ) (r : HMat ℕ → ℝ) : Prop where
  nn : ∀ ⦃A⦄, A ∈ mixedDom m u 0 → 0 ≤ r A
  mono : MonotoneOn r (mixedDom m u 0)
  affine : ∀ ⦃A d⦄, A ∈ mixedDom m u 0 → d.On (m ∪ u) → d.Step →
    r (A+d+d) + r A = 2 * r (A+d)

theorem growth {T : Tower} [T.Laws] {C : Sheet} {F : Pen T C} {ℓ : C.LocLen}
    (hf : PenExt.Ex F) (hl : LocalOn F ℓ) (hs : F.supp = m ∪ u) (hd : F.dom = mixedDom m u 0) :
    Growth m u (fun a => ℓ.obj (F.obj a)) where
  nn := fun _ h => ℓ.nonneg (hl (hd.symm.subset h))
  mono := hd ▸ rankMon hf.toLex hl
  affine := fun _ _ ha ho he => affine hf hl (hd.symm.subset ha) (hs.symm ▸ ho) he

theorem pushDiag {p : ℚ} (hp : 0 ≤ p) (h : S ⊆ m ∪ u) (ha : A ∈ mixedDom m u t) :
    A + (p : ℝ) • diagId S ∈ mixedDom m u t :=
  mixedAdd ha (widthScale (diagWidth h) p) (smul_nonneg (by positivity) (diagPos S))

theorem axisDom (hi : i ∈ m ∪ u) {p : ℚ} (hp : 0 ≤ p) (ha : A ∈ mixedDom m u t) :
    A + (p : ℝ) • diagId {i} ∈ mixedDom m u t :=
  pushDiag hp (Finset.singleton_subset_iff.mpr hi) ha

namespace Growth
variable (g : Growth m u r)
include g

theorem steps (ha : A ∈ mixedDom m u 0) {d : HMat ℕ} (ho : d.On (m ∪ u)) (hd : d.Step)
    (n : ℕ) : r (A+n • d) = r A + n * (r (A+d) - r A) := by
  have aux (j : ℕ) : A+j • d ∈ mixedDom m u 0 ∧
      r (A+j • d+d) - r (A+j • d) = r (A+d) - r A ∧
      r (A+j • d) = r A + j * (r (A+d) - r A) := by
    induction j with
    | zero => simpa using ha
    | succ j ih =>
      rw [succ_nsmul, ← add_assoc, Nat.cast_succ]
      refine ⟨mixedAdd ih.1 (stepWidth hd ho) (stepPos hd),?_,?_⟩
      · linarith only [g.affine ih.1 ho hd,ih.2.1]
      · linarith only [ih.2.1,ih.2.2]
  exact (aux n).2.2

theorem scale (ha : A ∈ mixedDom m u 0) (hi : i ∈ m ∪ u)
    {p : ℚ} (hp : 0 < p) :
    r (A + (p : ℝ) • diagId {i}) = r A + (p : ℝ) * (r (A + diagId {i}) - r A) := by
  let d := ((p.den : ℝ)⁻¹) • diagId {i}
  have hden : (p.den : ℝ) ≠ 0 := by exact_mod_cast p.den_ne_zero
  have pd : 0 < (p.den : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast p.den_pos)
  have hd : d.Step := by simpa [d] using axis i pd
  have ho : d.On (m ∪ u) := by
    simpa [d] using (widthScale (diagWidth (Finset.singleton_subset_iff.mpr hi)) (p.den : ℚ)⁻¹).on
  have h := g.steps ha ho hd p.den
  have k := g.steps ha ho hd p.num.toNat
  have eq : (p.num.toNat : ℝ) = (p.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hp.le)
  unfold d at h k
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hden,
    one_smul] at h
  rw [← Nat.cast_smul_eq_nsmul ℝ, eq, smul_smul,
    ← div_eq_mul_inv, ← Rat.cast_def] at k
  rw [k,h]
  rw [Rat.cast_def]
  field_simp
  <;> ring
end Growth
end

section
open HMat
variable {m u S R : Finset ℕ} {i : ℕ} {A B D t : HMat ℕ}

variable {r : HMat ℕ → ℝ}

namespace Growth
variable (g : Growth m u r)
include g

theorem affineBack (ha : A ∈ mixedDom m u 0) (hi : i ∈ m ∪ u)
    {p : ℚ} (hp : 0 < p) (hb : A - (p : ℝ) • diagId {i} ∈ mixedDom m u 0) :
    r (A - (p : ℝ) • diagId {i}) = r A - (p : ℝ) * (r (A + diagId {i}) - r A) := by
  have he := g.affine hb (widthScale (diagWidth (Finset.singleton_subset_iff.mpr hi)) p).on
    (axis i hp)
  rw [sub_add_cancel, g.scale ha hi hp] at he
  linarith

theorem away (ha : A ∈ mixedDom m u 0) (hi : i ∈ m ∪ u) (hm : i ∉ m) :
    r (A + diagId {i}) = r A := by
  have h1 : A + diagId {i} ∈ mixedDom m u 0 := by
    simpa using axisDom hi (p := 1) zero_le_one ha
  refine le_antisymm ?_ (g.mono ha h1 (le_add_of_nonneg_right (diagPos _)))
  by_contra! h
  obtain ⟨p,hp,hq⟩ := exists_rat_btwn (lt_add_one (r A / (r (A + diagId {i}) - r A)))
  have hp' : 0 < p := Rat.cast_pos.mp ((div_nonneg (g.nn ha) (sub_nonneg.mpr h.le)).trans_lt hp)
  have hb : A - (p : ℝ) • diagId {i} ∈ mixedDom m u 0 := by
    rw [sub_eq_add_neg, ← neg_smul, ← Rat.cast_neg]
    exact twist ha (widthScale (diagWidth (Finset.singleton_subset_iff.mpr hi)) _)
      (nullDiag (Finset.disjoint_singleton_right.mpr hm) _)
  have h2 := g.nn hb
  rw [g.affineBack ha hi hp' hb] at h2
  exact (not_lt_of_ge (sub_nonneg.mp h2)) ((div_lt_iff₀ (sub_pos.mpr h)).mp hp)

theorem ignoreAux (ha : A ∈ mixedDom m u 0) (hs : S ⊆ u) (hm : Disjoint m S)
    {p : ℚ} (hp : 0 < p) : r (A + (p : ℝ) • diagId S) = r A := by
  induction S using Finset.induction_on with
  | empty => simp [diagEmpty]
  | @insert i S hi ih =>
    have hi' := hs (Finset.mem_insert_self i S)
    have hs' := Finset.insert_subset_iff.mp hs
    have a := Finset.disjoint_insert_right.mp hm
    have b := pushDiag hp.le (hs'.2.trans Finset.subset_union_right) ha
    have hu : i ∈ m ∪ u := Finset.mem_union_right _ hi'
    rw [diagInsert hi, smul_add, ← add_assoc, g.scale b hu hp, g.away b hu a.1,
      sub_self, mul_zero, add_zero, ih hs'.2 a.2]

theorem ignoreSub (ha : A ∈ mixedDom m u 0) (hm : Disjoint m u) {p : ℚ} (hp : 0 < p) :
    r (A - (p : ℝ) • diagId u) = r A := by
  have hb : A - (p : ℝ) • diagId u ∈ mixedDom m u 0 := by
    rw [sub_eq_add_neg, ← neg_smul, ← Rat.cast_neg]
    exact twist ha (widthScale (diagWidth Finset.subset_union_right) _) (nullDiag hm _)
  simpa using (g.ignoreAux hb (Finset.Subset.refl u) hm hp).symm
end Growth
end

section
open HMat
variable {m u S R : Finset ℕ} {i : ℕ} {A B D t : HMat ℕ}

variable {r : HMat ℕ → ℝ}

theorem diagDrop {p : ℚ} (hp : 0 < p) (h : S ⊆ m ∪ u)
    (ha : A ∈ mixedDom m u t) (hb : A - (p : ℝ) • diagId (m ∪ u) ∈ mixedDom m u t) :
    A - (p : ℝ) • diagId S ∈ mixedDom m u t :=
  mixedUpper hb (widthSub ha.1 (widthScale (diagWidth h) _))
    (sub_le_sub le_rfl (smul_le_smul_of_nonneg_left (diagMono h) (by positivity)))

namespace Growth
variable (g : Growth m u r)
include g

theorem loss (ha : A ∈ mixedDom m u 0) {p : ℚ} (hp : 0 < p)
    (hb : A - (p : ℝ) • diagId (m ∪ u) ∈ mixedDom m u 0)
    (h : S ⊆ m ∪ u) :
    r A - (p : ℝ) * S.card * r (A + diagId (m ∪ u)) ≤ r (A - (p : ℝ) • diagId S) := by
  induction S using Finset.induction_on with
  | empty => simp [diagEmpty]
  | @insert i S hi ih =>
    obtain ⟨hi',hs⟩ := Finset.insert_subset_iff.mp h
    have ha' := diagDrop hp hs ha hb
    have hb' := diagDrop hp h ha hb
    rw [diagInsert hi, smul_add, ← sub_sub] at hb' ⊢
    rw [g.affineBack ha' hi' hp hb', Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    have hv := diagMono (Finset.singleton_subset_iff.mpr hi')
    have hw := sub_le_self A (smul_nonneg (show (0:ℝ) ≤ p by positivity) (diagPos S))
    have hn := g.mono
      (mixedAdd ha' (diagWidth (Finset.singleton_subset_iff.mpr hi')) (diagPos _))
      (mixedAdd ha (diagWidth (Finset.Subset.refl _)) (diagPos _)) (add_le_add hw hv)
    have hn' := sub_le_self (r (A - (p : ℝ) • diagId S + diagId {i})) (g.nn ha')
    linarith only [ih hs,mul_le_mul_of_nonneg_left (hn'.trans hn) (show (0:ℝ) ≤ p by positivity)]
end Growth
end

/- An upper bound by interpolation on all but one marker. -/

section
open HMat
variable {m u S R : Finset ℕ} {i : ℕ} {A B D t : HMat ℕ}

variable {r : HMat ℕ → ℝ}

namespace Growth
variable (g : Growth m u r)
include g
theorem oneAxis (ha : A ∈ mixedDom m u 0) (hi : i ∈ m ∪ u)
    {q b : ℚ} (hq : 0 < q) (hq' : q ≤ 1) (hb : 0 < b)
    (h : (q : ℝ) • diagId m ≤ A) (him : i ∈ m) :
    (q : ℝ) * r (A + (b : ℝ) • diagId {i}) ≤ (1 + 2 * (b : ℝ)) * r A := by
  have hi' := Finset.singleton_subset_iff.mpr him
  have hq2 : 0 < q / 2 := by positivity
  have hd : A - ((q / 2 : ℚ) : ℝ) • diagId {i} ∈ mixedDom m u 0 := by
    apply mixedUpper (basePos hq2) (widthSub ha.1 (widthScale (diagWidth
      (Finset.singleton_subset_iff.mpr hi)) _))
    rw [le_sub_iff_add_le]
    refine (add_le_add le_rfl (smul_le_smul_of_nonneg_left (diagMono hi') (by positivity))).trans ?_
    rw [← add_smul, Rat.cast_div, Rat.cast_ofNat, add_halves]
    exact h
  have hn := g.nn hd
  rw [g.affineBack ha hi hq2 hd, Rat.cast_div, Rat.cast_ofNat] at hn
  rw [g.scale ha hi hb]
  have h1 : (q : ℝ) ≤ 1 := by exact_mod_cast hq'
  linarith only [mul_nonneg (show 0 ≤ (b : ℝ) by positivity) hn,
    mul_le_of_le_one_left (g.nn ha) h1]

theorem manyAxes (hS : S ⊆ m) {q b : ℚ} (hq : 0 < q) (hq' : q ≤ 1) (hb : 0 < b) :
    (q : ℝ)^S.card * r ((q : ℝ) • diagId m + (b : ℝ) • diagId S) ≤
    (1 + 2 * (b : ℝ))^S.card * r ((q : ℝ) • diagId m) := by
  induction S using Finset.induction_on with
  | empty => simp [diagEmpty]
  | @insert i S h ih =>
    obtain ⟨hi,hs⟩ := Finset.insert_subset_iff.mp hS
    have ha := pushDiag hb.le (hs.trans Finset.subset_union_left) (basePos (u := u) hq)
    have hb' := g.oneAxis ha (Finset.mem_union_left _ hi) hq hq' hb
      (le_add_of_nonneg_right (smul_nonneg (by positivity) (diagPos _))) hi
    rw [diagInsert h, smul_add, ← add_assoc, Finset.card_insert_of_notMem h,
      pow_succ,pow_succ, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hb' (by positivity)).trans ?_
    rw [← mul_assoc, mul_comm ((q : ℝ)^S.card), mul_assoc, mul_comm ((1+2*(b : ℝ))^S.card), mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih hs) (by positivity)
end Growth
end

section
open HMat
variable {m u S R : Finset ℕ} {i : ℕ} {A B D t : HMat ℕ}

variable {r : HMat ℕ → ℝ}

theorem tinyRat (k ε : ℝ) (he : 0 < ε) :
    ∃ q : ℚ, 0 < q ∧ q ≤ 1 ∧ (q : ℝ) * k < ε := by
  have hn : 0 < max k 0 + 1 := by positivity
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min (div_pos he hn) zero_lt_one)
  refine ⟨q, Rat.cast_pos.mp hq, ?_, ?_⟩
  · exact_mod_cast (lt_min_iff.mp hq').2.le
  · exact lt_trans (mul_lt_mul_of_pos_left ((le_max_left k 0).trans_lt (lt_add_one _)) hq)
      ((lt_div_iff₀ hn).mp (lt_min_iff.mp hq').1)

def DiagonalLaw (m : Finset ℕ) (r : HMat ℕ → ℝ) : Prop :=
  ∃ c : ℝ, ∀ q : ℚ, 0 < q → r ((q : ℝ) • diagId m) = c * (q : ℝ)^m.card

theorem Growth.small (g : Growth m u r) (law : DiagonalLaw m r)
    (hi : i ∈ m) (hm : Disjoint m u) {b : ℚ} (hb : 0 < b)
    {ε : ℝ} (he : 0 < ε) :
    ∃ q : ℚ, 0 < q ∧ r ((q : ℝ) • diagId m + (b : ℝ) • diagId ((m ∪ u).erase i)) < ε := by
  obtain ⟨c,hc⟩ := law
  obtain ⟨q,hq,hq',hk⟩ := tinyRat ((1+2*(b : ℝ))^(m.erase i).card * c) ε he
  have hiu : i ∉ u := Finset.disjoint_left.mp hm hi
  have eq : (m ∪ u).erase i = m.erase i ∪ u := by
    ext j
    simp only [Finset.mem_erase,Finset.mem_union]
    by_cases hj : j = i
    · simp [hj,hiu]
    · simp [hj]
  refine ⟨q,hq,?_⟩
  have ha := pushDiag hb.le ((Finset.erase_subset i m).trans Finset.subset_union_left)
    (basePos (m := m) (u := u) hq)
  rw [eq,diagUnion (Disjoint.mono_left (Finset.erase_subset i m) hm),
      smul_add, ← add_assoc,g.ignoreAux ha (Finset.Subset.refl _) hm hb]
  have h := g.manyAxes (Finset.erase_subset i m) hq hq' hb
  rw [hc q hq, ← Finset.card_erase_add_one hi, pow_succ] at h
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (q : ℝ)^(m.erase i).card)
  exact h.trans_lt (by
    convert mul_lt_mul_of_pos_left hk (by positivity : 0 < (q : ℝ)^(m.erase i).card) using 1
    ring)
end

/- Bounds for a row with one nonzero marker coordinate. -/

section
open HMat
variable {m u S R : Finset ℕ} {i : ℕ} {A B D t : HMat ℕ}

theorem rowQuad (w : QRow ℕ) (x : QCol ℕ) :
    w.sq.quad x = ‖(w * x) () ()‖ ^ 2 := by
  rw [sqValue,Quaternion.normSq_eq_norm_mul_self,sq]

theorem pin (w : QRow ℕ) (hw : w.Cols S) (hi : w () i ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ ∀ x : QCol ℕ,
      ‖x i ()‖^2 ≤ k * (w.sq.quad x + (diagId (S.erase i)).quad x) := by
  let e := QMat.single () i (w () i)
  have he : e.Cols {i} := by
    intro a b h
    by_contra hn
    simp [e,QMat.single_apply,show b ≠ i by simpa using hn] at h
  let v := w - e
  have hv : v.Cols (S.erase i) := by
    intro a b hn
    rw [Finset.mem_erase]
    have hb : b ≠ i := by
      intro hz
      cases a
      simp [v,e,hz,QMat.single_apply] at hn
    exact ⟨hb,hw (by simpa [v,e,hb,QMat.single_apply] using hn)⟩
  obtain ⟨p,hp,h⟩ := ClosurePenSteps.bound (a := v.sq) (onRows (hv.adj.mul v))
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hp2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi)
  refine ⟨2 * (1 + (p : ℝ)) / ‖w () i‖^2, by positivity, ?_⟩
  intro x
  have hz := HMat.le_iff.mp h x
  rw [← Rat.cast_smul_eq_qsmul ℝ, smul_quad,rowQuad] at hz
  have hEq : w () i * x i () = (w * x) () () - (v * x) () () := by
    rw [show v = w - e from rfl,QMat.sub_mul,QMat.sub_apply,sub_sub_cancel,
        QMat.mul_apply_of_cols he]
    simp [e,QMat.single_apply]
  have h1 := norm_sub_le ((w * x) () ()) ((v * x) () ())
  rw [← hEq, norm_mul] at h1
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow] at h2
  rw [rowQuad, div_mul_eq_mul_div,le_div_iff₀ hp2, mul_comm]
  have h3 := HMat.nonneg_iff.mp (diagPos (S.erase i)) x
  nlinarith only [h2,hz,h3, mul_nonneg hp'.le (sq_nonneg ‖(w*x) () ()‖),
    sq_nonneg (‖(w*x) () ()‖ - ‖(v*x) () ()‖)]
end

section
open HMat
variable {m u S R : Finset ℕ} {i : ℕ} {A B D t : HMat ℕ}

theorem dominates (hA : A.On S) {w : QRow ℕ} {c : ℚ} (hc : 0 < c)
    (hw : w.Cols S) (hi : w () i ≠ 0) :
    ∃ b : ℚ, 0 < b ∧ ∃ n : ℕ,
      A ≤ (b : ℝ) • diagId (S.erase i) + n • ((c : ℝ) • w.sq) := by
  obtain ⟨k,hk,h⟩ := pin w hw hi
  obtain ⟨t,ht,hu⟩ := ClosurePenSteps.bound hA
  have ht' : 0 < (t : ℝ) := by positivity
  obtain ⟨b,hb⟩ := exists_rat_gt ((t : ℝ) * (1 + k))
  obtain ⟨n,hn⟩ := exists_nat_gt ((t : ℝ) * k / (c : ℝ))
  have hn' := (div_lt_iff₀ (show 0 < (c : ℝ) by positivity)).mp hn
  refine ⟨b, Rat.cast_pos.mp (lt_trans (by positivity) hb), n, hu.trans ?_⟩
  rw [← Rat.cast_smul_eq_qsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  refine HMat.le_iff.mpr fun x => ?_
  have eq : diagId S = diagId (S.erase i) + diagId {i} := by
    rw [← diagInsert (Finset.notMem_erase i S),Finset.insert_erase (hw hi)]
  have hv := HMat.nonneg_iff.mp (diagPos (S.erase i)) x
  have hw' := HMat.nonneg_iff.mp (sqPos w) x
  rw [eq,smul_quad,add_quad,diagQuad {i},Finset.sum_singleton,add_quad,smul_quad,smul_quad]
  linarith only [mul_le_mul_of_nonneg_left (h x) ht'.le,
    mul_le_mul_of_nonneg_right hb.le hv,mul_le_mul_of_nonneg_right hn'.le hw']
end

/- Injectivity from the diagonal law, without computing a determinant. -/

section
open HMat
variable {m u S R : Finset ℕ} {i : ℕ} {A B D t : HMat ℕ}

variable {T : Tower} {C : Sheet} {F : Pen T C} {ℓ : C.LocLen}
    {d e : HMat ℕ} {s t' : T.A}

structure MixedPencil (m u : Finset ℕ) (F : Pen T C) (ℓ : C.LocLen) : Prop where
  exact : PenExt.Ex F
  supp : F.supp = m ∪ u
  dom : F.dom = mixedDom m u 0
  loc : LocalOn F ℓ
  law : DiagonalLaw m (fun a => ℓ.obj (F.obj a))

theorem MixedPencil.grow [T.Laws] (h : MixedPencil m u F ℓ) :
    Growth m u (fun a => ℓ.obj (F.obj a)) :=
  growth h.exact h.loc h.supp h.dom

theorem inject [T.Laws] [ℓ.Strict] (hf : MixedPencil m u F ℓ)
    (hm : Disjoint m u) (ho : d.On (m ∪ u)) (hd : d.Step) (hn : ¬NullBlock m d)
    (hp : T.Pencil d s t') (ha : A ∈ F.dom) : (F.map A (A+d) s).Mono := by
  have hx : d.On F.supp := by rwa [hf.supp]
  apply isMonoOfSmall hf.exact.toLex hf.loc hx hd hp ha
  intro ε he
  obtain ⟨_,w,c,_,hc,rfl⟩ := hd
  have hw := rowSupport hc ho
  obtain ⟨i,hi,hwi⟩ : ∃ i ∈ m, w () i ≠ 0 := by
    by_contra! h
    apply hn
    intro i hi j _
    rw [mat_smul,QMat.smul_apply,mat_sq,prodUnit,QMat.adj_apply,h i hi,star_zero,
      zero_mul,smul_zero]
  obtain ⟨b,hb,n,hn⟩ := dominates (hf.dom.subset ha).1.on hc hw hwi
  obtain ⟨q,hq,hq'⟩ := hf.grow.small hf.law hi hm hb he
  refine ⟨_,hf.dom.symm.subset (pushDiag hb.le (Finset.erase_subset _ _)
      (basePos hq)),hq',n,hn.trans ?_⟩
  exact add_le_add (le_add_of_nonneg_left (smul_nonneg (by positivity) (diagPos _))) le_rfl
end

/- Composition and rotation of sections, spending a positive marker reserve. -/

section
open HMat
variable {m u S R : Finset ℕ} {i : ℕ} {A B D t : HMat ℕ}

variable {T : Tower} {d e : HMat ℕ} {s t' : T.A}

structure Safe (T : Tower) (m u : Finset ℕ) (d : HMat ℕ) (s : T.A) : Prop where
  width : d.Width (m ∪ u)
  nonneg : 0 ≤ d
  mem : s ∈ T.H d
  mono {C : Sheet} {F : Pen T C} {ℓ : C.LocLen} [ℓ.Strict] :
    MixedPencil m u F ℓ → ∀ {A}, A ∈ F.dom → (F.map A (A+d) s).Mono

def Reach (T : Tower) (m u : Finset ℕ) (d : HMat ℕ) : Prop := ∃ s, Safe T m u d s

theorem zeroWidth (S : Finset ℕ) : (0 : HMat ℕ).Width S := by
  simpa using widthScale (diagWidth (Finset.Subset.refl S)) 0

namespace Reach
variable [T.Laws]

theorem start : Reach T m u 0 := by
  refine ⟨1,zeroWidth _,le_rfl,?_,?_⟩
  · rw [Tower.H_zero]
    exact Submodule.one_le.mp le_rfl
  intro C F ℓ _ hf A ha
  rw [add_zero,hf.exact.map_one ha]
  exact Ob.mono_id _

theorem combine (a : Reach T m u d) (b : Reach T m u e) : Reach T m u (d+e) := by
  obtain ⟨s,hs⟩ := a
  obtain ⟨t,ht⟩ := b
  refine ⟨s*t,widthAdd hs.width ht.width,add_nonneg hs.nonneg ht.nonneg,
    Tower.mul_mem hs.mem ht.mem,?_⟩
  intro C F ℓ _ hf A ha
  have hb := hf.dom.symm.subset (mixedAdd (hf.dom.subset ha) hs.width hs.nonneg)
  have hc := hf.dom.symm.subset (mixedAdd (hf.dom.subset hb) ht.width ht.nonneg)
  rw [← add_assoc,mul_comm, ← hf.exact.map_comp ha hb hc (by simpa using hs.mem)
    (by simpa using ht.mem)]
  exact (ht.mono hf hb).comp (hs.mono hf ha) (by simp)

theorem step (hm : Disjoint m u) (ho : d.On (m ∪ u)) (hd : d.Step)
    (hn : ¬NullBlock m d) : Reach T m u d := by
  obtain ⟨s,t,hp⟩ := Tower.Laws.exists_pencil (T := T) hd
  exact ⟨s,stepWidth hd ho,stepPos hd,hp.left,fun hf _ ha => inject hf hm ho hd hn hp ha⟩

theorem arrow (hm : Disjoint m u) {w : QRow ℕ} (hw : w.Ray .E)
    (hs : w.Cols (m ∪ u)) (hi : i ∈ m) (hn : w () i ≠ 0) {p : ℚ} (hp : 0 < p) :
    Reach T m u ((p : ℝ) • w.sq) := by
  apply step hm (widthScale (sqWidth hw hs) p).on ⟨.E,w,p,hw,hp,rfl⟩
  intro hz
  have h := hz i hi i hi
  rw [mat_smul,QMat.smul_apply,mat_sq,prodUnit,QMat.adj_apply] at h
  exact smul_ne_zero (show (p : ℝ) ≠ 0 by positivity) (mul_ne_zero (star_ne_zero.mpr hn) hn) h
end Reach
end

section
open HMat
variable {m u S R : Finset ℕ} {i : ℕ} {A B D t : HMat ℕ}

variable {T : Tower} {d e : HMat ℕ} {s t' : T.A}

theorem squareSum (v w : QRow ℕ) :
    (v+w).sq + (v-w).sq = v.sq + v.sq + (w.sq + w.sq) := by
  apply HMat.ext
  simp only [mat_add,mat_sq,QMat.adj_add,QMat.adj_sub,QMat.add_mul,QMat.sub_mul,
    QMat.mul_add,QMat.mul_sub]
  abel

theorem scaleSq (v : QRow ℕ) (a : ℝ) : (a • v).sq = (a ^ 2) • v.sq := by
  apply HMat.ext
  rw [mat_smul,mat_sq,mat_sq,QMat.adj_smul,QMat.smul_mul,QMat.mul_smul,smul_smul,sq]

theorem rotate (a b z : ℚ) (i : ℕ) (w : QRow ℕ) :
    e + (a : ℝ) • diagId {i} + (b : ℝ) • w.sq =
    e + ((a-b*z^2 : ℚ) : ℝ) • diagId {i} +
      ((b/2 : ℚ) : ℝ) • ((z : ℝ) • QMat.unitRow i + w).sq +
      ((b/2 : ℚ) : ℝ) • ((z : ℝ) • QMat.unitRow i - w).sq := by
  rw [add_assoc (e + _), ← smul_add,squareSum,scaleSq,unitSq]
  push_cast
  module

theorem markUnit (hi : i ∈ m) (hcol : ∀ j ∈ m ∪ u, color j = .E)
    {p : ℚ} (hp : 0 < p) :
    ((p : ℝ) • QMat.unitRow i).Ray .E ∧ ((p : ℝ) • QMat.unitRow i).Cols (m ∪ u) ∧
    ((p : ℝ) • QMat.unitRow i) () i ≠ 0 := by
  have hi' := Finset.mem_union_left u hi
  have hs : ((p : ℝ) • QMat.unitRow i).Cols (m ∪ u) := by
    intro j k hk
    by_cases he : k = i
    · exact he.symm ▸ hi'
    · simp [QMat.smul_apply,QMat.unitRow,QMat.single_apply,he] at hk
  refine ⟨⟨fun _ _ h => (hcol _ (hs h)).symm,?_⟩,hs,?_⟩
  · intro j k
    rw [QMat.smul_apply, ← Quaternion.coe_mul_eq_smul, Quaternion.coe_ratCast]
    have hh := unitRay i
    rw [hcol i hi'] at hh
    exact mul_mem (SubfieldClass.ratCast_mem _ _) (hh.mem j k)
  · simp [QMat.smul_apply,QMat.unitRow,QMat.single_apply,hp.ne']
end

section
open HMat
variable {m u S R : Finset ℕ} {i : ℕ} {A B D t : HMat ℕ}

variable {T : Tower} {d e : HMat ℕ} {s t' : T.A}

theorem reserve [T.Laws] (hm : Disjoint m u) (hc : ∀ j ∈ m ∪ u, color j = .E)
    (hi : i ∈ m) (hw : d.Width (m ∪ u)) (hd : 0 ≤ d) :
    ∀ a : ℚ, 0 < a → Reach T m u (d + (a : ℝ) • diagId {i}) := by
  refine ClosurePenSteps.walk (zeroWidth _) hw hd (q := 1) zero_lt_one
    (P := fun d => ∀ a : ℚ, 0 < a → Reach T m u (d + (a : ℝ) • diagId {i})) ?_ ?_
  · intro a ha
    obtain ⟨hv,hs,hn⟩ := markUnit (p := 1) hi hc zero_lt_one
    simp only [Rat.cast_one,one_smul] at hv hs hn
    rw [zero_add, ← unitSq]
    exact Reach.arrow hm hv hs hi hn ha
  intro e f _ ho he _ _ _ ih a ha
  rw [add_right_comm]
  by_cases hn : ¬ NullBlock m f
  · exact (ih a ha).combine (Reach.step hm ho he hn)
  replace hn := not_not.mp hn
  obtain ⟨c,w,b,hc',hb,rfl⟩ := he
  have hw := rowSupport hb ho
  have wr : w.Ray .E := by
    refine ⟨fun _ _ h => (hc _ (hw h)).symm,?_⟩
    intro j k
    by_cases h : w j k = 0
    · rw [h]; exact zero_mem _
    · have eq : c = .E := (hc'.color h).trans (hc k (hw h))
      rw [← eq]
      exact hc'.mem j k
  have hw0 : w () i = 0 := by
    have hz := hn i hi i hi
    rw [mat_smul,QMat.smul_apply,mat_sq,prodUnit,QMat.adj_apply] at hz
    by_contra ne
    exact smul_ne_zero (show (b : ℝ) ≠ 0 by positivity) (mul_ne_zero (star_ne_zero.mpr ne) ne) hz
  obtain ⟨z,hz,hz'⟩ := exists_between (lt_min (div_pos ha hb) zero_lt_one)
  have hr : 0 < a - b*z^2 := by
    rw [sub_pos,mul_comm, ← lt_div_iff₀ hb,sq]
    exact (mul_le_of_le_one_right hz.le (lt_min_iff.mp hz').2.le).trans_lt (lt_min_iff.mp hz').1
  obtain ⟨vr,vs,vn⟩ := markUnit hi hc hz
  let v := (z : ℝ) • QMat.unitRow i
  have plus : (v+w).Cols (m ∪ u) := by
    intro j k h
    by_contra he
    exact h (by rw [QMat.add_apply,vs.eq_zero he,hw.eq_zero he,add_zero])
  have minus : (v-w).Cols (m ∪ u) := by
    intro j k h
    by_contra he
    exact h (by rw [QMat.sub_apply,vs.eq_zero he,hw.eq_zero he,sub_zero])
  have left : (v+w).Ray .E := by
    refine ⟨fun _ _ h => (hc _ (plus h)).symm,?_⟩
    intro j k
    rw [QMat.add_apply]
    exact add_mem (vr.mem j k) (wr.mem j k)
  have right : (v-w).Ray .E := by
    refine ⟨fun _ _ h => (hc _ (minus h)).symm,?_⟩
    intro j k
    rw [QMat.sub_apply]
    exact sub_mem (vr.mem j k) (wr.mem j k)
  rw [rotate a b z]
  exact ((ih _ hr).combine (Reach.arrow hm left plus hi
    (by rw [QMat.add_apply,hw0,add_zero]; exact vn) (half_pos hb))).combine
    (Reach.arrow hm right minus hi (by rw [QMat.sub_apply,hw0,sub_zero]; exact vn) (half_pos hb))
end

/- Dominate an arbitrary change vanishing on the marker block. -/

section
open HMat
variable {m u S R : Finset ℕ} {i : ℕ} {A B D t : HMat ℕ}

private theorem reBound (z : ℍ) : z.re ≤ ‖z‖ := by
  have e := Quaternion.normSq_eq_norm_mul_self z
  rw [Quaternion.normSq_def'] at e
  nlinarith [norm_nonneg z, sq_nonneg z.imI, sq_nonneg z.imJ, sq_nonneg z.imK]


theorem product_bound {x y X Y δ : ℝ} (hd : 0 < δ) (hx : x^2 ≤ X) (hy : y^2 ≤ Y) :
    x * y ≤ δ * X + δ⁻¹ * Y := by
  apply le_of_mul_le_mul_left _ hd
  rw [mul_add,← mul_assoc, ← mul_assoc δ δ⁻¹, mul_inv_cancel₀ hd.ne',one_mul]
  nlinarith only [mul_le_mul_of_nonneg_left hx (mul_self_nonneg δ),hy,sq_nonneg (δ*x-y),
    sq_nonneg (δ*x),sq_nonneg y]

theorem weighted (hw : D.On (m ∪ u)) (hz : NullBlock m D) {p : ℚ} (hp : 0 < p) :
    ∃ q : ℚ, 0 < q ∧ D ≤ (p : ℝ) • diagId (m ∪ u) + (q : ℝ) • diagId u := by
  let S := m ∪ u
  let C := ∑ j ∈ S, ∑ i ∈ S, ‖D i j‖
  have hc : 0 ≤ C := by unfold C; positivity
  let δ : ℝ := (p : ℝ) / (1+C)
  have hd : 0 < δ := by unfold δ; positivity
  have hdp : C*δ ≤ p := by
    have eq : (1+C)*δ = p := mul_div_cancel₀ _ (by positivity)
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hd.le).trans eq.le
  obtain ⟨q,hq⟩ := exists_rat_gt (C*δ⁻¹)
  refine ⟨q,Rat.cast_pos.mp ((by positivity : 0 ≤ C*δ⁻¹).trans_lt hq),HMat.le_iff.mpr ?_⟩
  intro x
  let N (s : Finset ℕ) := ∑ i ∈ s, ‖x i ()‖^2
  have nn (s) : 0 ≤ N s := by unfold N; positivity
  have one (s : Finset ℕ) (j) (hj : j ∈ s) : ‖x j ()‖^2 ≤ N s :=
    Finset.single_le_sum (f := fun k => ‖x k ()‖^2) (fun _ _ => sq_nonneg _) hj
  rw [expandQuad hw,add_quad,smul_quad,smul_quad,diagQuad,diagQuad]
  refine le_trans (b := C*(δ*N S + δ⁻¹*N u)) ?_ ?_
  · unfold C
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    apply (reBound _).trans
    rw [norm_mul,norm_mul,Quaternion.norm_star,mul_comm ‖x i ()‖,mul_assoc]
    by_cases h : i ∈ m ∧ j ∈ m
    · rw [hz i h.1 j h.2,norm_zero,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    by_cases h' : i ∈ m
    · exact product_bound hd (one S i hi) (one u j ((Finset.mem_union.mp hj).resolve_left
        (fun hj' => h ⟨h',hj'⟩)))
    · rw [mul_comm]
      exact product_bound hd (one S j hj) (one u i ((Finset.mem_union.mp hi).resolve_left h'))
  · rw [mul_add,← mul_assoc,← mul_assoc C]
    exact add_le_add (mul_le_mul_of_nonneg_right hdp (nn _))
      (mul_le_mul_of_nonneg_right hq.le (nn _))
end

section
open HMat
variable {m u S R : Finset ℕ} {i : ℕ} {A B D t : HMat ℕ}

variable {T : Tower} {d e : HMat ℕ} {s t' : T.A}

theorem negWidth (h : A.Width S) : (-A).Width S := by simpa using widthScale h (-1)

theorem scalarMono {p q : ℝ} (h : p ≤ q) (ha : 0 ≤ A) : p • A ≤ q • A := by
  refine HMat.le_iff.mpr fun x => ?_
  rw [smul_quad,smul_quad]
  exact mul_le_mul_of_nonneg_right h (HMat.nonneg_iff.mp ha x)

structure Plan (T : Tower) (m u : Finset ℕ) (D : HMat ℕ) where
  frame : Match.Frame m u D
  R : ℕ → HMat ℕ
  small : ∀ p : ℚ, 0 < p → ∀ᶠ n in atTop, ∃ b : ℚ, 0 < b ∧
    R n ≤ (p : ℝ) • diagId (m ∪ u) + (b : ℝ) • diagId u
  s : ℕ → T.A
  t : ℕ → T.A
  left (n) : Safe T m u (R n) (s n)
  right (n) : Safe T m u (R n + D) (t n)

theorem makePlan (T : Tower) [T.Laws] (h : Match.Frame m u D) : Nonempty (Plan T m u D) := by
  rcases m.eq_empty_or_nonempty with he | ⟨i,hi⟩
  · obtain ⟨s,hs⟩ := Reach.start (T := T) (m := m) (u := u)
    refine ⟨⟨h,fun _ => 0,?_,fun _ => s,fun _ => s,fun _ => hs,fun _ => by
      rw [h.markerless he,add_zero]; exact hs⟩⟩
    intro p hp
    exact Eventually.of_forall (fun _ => ⟨p,hp, add_nonneg
      (smul_nonneg (by positivity) (diagPos _)) (smul_nonneg (by positivity) (diagPos _))⟩)
  obtain ⟨q,_,hq,tq⟩ := exists_seq_strictAnti_tendsto (0 : ℚ)
  have both (n : ℕ) : ∃ (R : HMat ℕ) (b : ℚ) (s t : T.A), 0 < b ∧
      R ≤ (↑(q n + q n) : ℝ) • diagId (m ∪ u) + (b : ℝ) • diagId u ∧
      Safe T m u R s ∧ Safe T m u (R+D) t := by
    obtain ⟨b,hb,hle⟩ := weighted (negWidth h.width).on (nullNegative (nullFrame h)) (hq n)
    let A := (q n : ℝ) • diagId (m ∪ u) + (b : ℝ) • diagId u
    have hw : A.Width (m ∪ u) := widthAdd (widthScale (diagWidth (Finset.Subset.refl _)) _)
      (widthScale (diagWidth Finset.subset_union_right) _)
    have hpos : 0 ≤ A := add_nonneg (smul_nonneg (Rat.cast_nonneg.mpr (hq n).le) (diagPos _))
      (smul_nonneg (by positivity) (diagPos _))
    obtain ⟨s,hs⟩ := reserve (T := T) h.disjoint h.color hi hw hpos _ (hq n)
    obtain ⟨t,ht⟩ := reserve (T := T) h.disjoint h.color hi (widthAdd hw h.width)
      (neg_le_iff_add_nonneg.mp hle) _ (hq n)
    refine ⟨_,b,s,t,hb,?_,hs,by rw [add_right_comm]; exact ht⟩
    unfold A
    rw [add_right_comm,Rat.cast_add,add_smul]
    exact add_le_add (add_le_add le_rfl (smul_le_smul_of_nonneg_left
      (diagMono (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hi)))
      (Rat.cast_nonneg.mpr (hq n).le))) le_rfl
  choose R b s t hb hr hs ht using both
  refine ⟨⟨h,R,?_,s,t,hs,ht⟩⟩
  intro p hp
  filter_upwards [(tq.add tq).eventually (gt_mem_nhds (show (0 : ℚ) + 0 < p by simpa))] with n hn
  exact ⟨b n,hb n,(hr n).trans (add_le_add (scalarMono
    (Rat.cast_le.mpr (le_of_lt hn)) (diagPos _)) le_rfl)⟩
end

/- Continuity for any quantity with monotone value and monotone complement. -/

section
open HMat
variable {m u S R : Finset ℕ} {i : ℕ} {A B D t : HMat ℕ}

variable {r : HMat ℕ → ℝ}

theorem dropSmall (ha : A ∈ mixedDom m u t) {p p' : ℚ} (hp : p ≤ p')
    (hb : A - (p' : ℝ) • diagId (m ∪ u) ∈ mixedDom m u t) :
    A - (p : ℝ) • diagId (m ∪ u) ∈ mixedDom m u t :=
  mixedUpper hb (widthSub ha.1 (widthScale (diagWidth (Finset.Subset.refl _)) p))
    (sub_le_sub le_rfl (scalarMono (Rat.cast_le.mpr hp) (diagPos _)))

theorem dropAux (ha : A ∈ mixedDom m u t) (h : Disjoint m u) (q : ℚ) :
    A - (q : ℝ) • diagId u ∈ mixedDom m u t := by
  rw [sub_eq_add_neg,← neg_smul, ← Rat.cast_neg]
  exact twist ha (widthScale (diagWidth Finset.subset_union_right) _) (nullDiag h _)

theorem Plan.lower {T : Tower} (P : Plan T m u D) (ha : A ∈ mixedDom m u t) :
    ∀ᶠ n in atTop, A - P.R n ∈ mixedDom m u t := by
  obtain ⟨p,hp,hb⟩ := (domainMixed m u t).lower ha
  filter_upwards [P.small p hp] with n hn
  obtain ⟨b,_,hb'⟩ := hn
  apply mixedUpper (dropAux hb P.frame.disjoint b) (widthSub ha.1 (P.left n).width)
  rw [sub_sub]
  exact sub_le_sub le_rfl hb'

structure Control (m u : Finset ℕ) (t : HMat ℕ) (r f : HMat ℕ → ℝ) : Prop where
  grow : Growth m u r
  domain : mixedDom m u t ⊆ mixedDom m u 0
  mono : MonotoneOn f (mixedDom m u t)
  gap : MonotoneOn (fun a => r a - f a) (mixedDom m u t)

theorem Growth.control (g : Growth m u r) : Control m u 0 r r :=
  ⟨g,Subset.rfl,g.mono,by simp only [sub_self];exact monotoneOn_const⟩
end

section
open HMat
variable {m u S R : Finset ℕ} {i : ℕ} {A B D t : HMat ℕ}

variable {r : HMat ℕ → ℝ}

namespace Control
variable {f : HMat ℕ → ℝ} (h : Control m u t r f)
include h

theorem approx (ha : A ∈ mixedDom m u t) (hd : Disjoint m u) {ε : ℝ} (he : 0 < ε) :
    ∃ p : ℚ, 0 < p ∧ ∀ (B : HMat ℕ), B.Width (m ∪ u) →
      ∀ q : ℚ, 0 < q → B ≤ (p : ℝ) • diagId (m ∪ u) + (q : ℝ) • diagId u →
        f A - ε < f (A-B) := by
  obtain ⟨a,ha',hb⟩ := (domainMixed m u t).lower ha
  let k := ((m ∪ u).card : ℝ) * r (A + diagId (m ∪ u))
  obtain ⟨b,hb',_,ht⟩ := tinyRat k ε he
  let p := min a b
  have hp : 0 < p := lt_min ha' hb'
  have hk : 0 ≤ k := mul_nonneg (by positivity) (h.grow.nn
    (mixedAdd (h.domain ha) (diagWidth (Finset.Subset.refl _)) (diagPos _)))
  have ht' : (p : ℝ) * (m ∪ u).card * r (A + diagId (m ∪ u)) < ε := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr (min_le_right _ _)) hk).trans_lt ht
  have hb1 := dropSmall ha (min_le_left a b) hb
  have hr := h.grow.loss (h.domain ha) hp (h.domain hb1) (Finset.Subset.refl _)
  refine ⟨p,hp,?_⟩
  intro B hw q hq hle
  have hc := dropAux hb1 hd q
  have hc' := h.grow.ignoreSub (h.domain hb1) hd hq
  have hAB : A - (p : ℝ) • diagId (m ∪ u) - (q : ℝ) • diagId u ≤ A - B := by
    rw [sub_sub]
    exact sub_le_sub le_rfl hle
  have hlow := h.mono hc (mixedUpper hc (widthSub ha.1 hw) hAB) hAB
  have hhigh := h.gap hc ha ((sub_le_self _ (smul_nonneg (by positivity) (diagPos _))).trans
    (sub_le_self _ (smul_nonneg (by positivity) (diagPos _))))
  dsimp only at hhigh
  linarith only [hlow,hhigh,hc',hr,ht']

theorem shiftLe (ha : A ∈ mixedDom m u t) (hd : Disjoint m u)
    (hw : D.Width (m ∪ u)) (hz : NullBlock m D) : f A ≤ f (A+D) := by
  by_contra! hlt
  obtain ⟨p,hp,hp'⟩ := h.approx ha hd (sub_pos.mpr hlt)
  obtain ⟨q,hq,hq'⟩ := weighted (negWidth hw).on (nullNegative hz) hp
  simpa using hp' _ (negWidth hw) q hq hq'

theorem shift (ha : A ∈ mixedDom m u t) (hd : Disjoint m u)
    (hw : D.Width (m ∪ u)) (hz : NullBlock m D) : f A = f (A+D) := by
  refine le_antisymm (h.shiftLe ha hd hw hz) ?_
  simpa using h.shiftLe (twist ha hw hz) hd (negWidth hw) (nullNegative hz)

theorem limit {T : Tower} (P : Plan T m u D) (ha : A ∈ mixedDom m u t) :
    Tendsto (fun n => f (A - P.R n)) atTop (𝓝 (f A)) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    obtain ⟨p,hp,hp'⟩ := h.approx ha P.frame.disjoint (sub_pos.mpr hc)
    filter_upwards [P.small p hp] with n hn
    obtain ⟨b,hb,hle⟩ := hn
    simpa using hp' _ (P.left n).width b hb hle
  · intro c hc
    filter_upwards [P.lower ha] with n hn
    exact (h.mono hn ha (sub_le_self _ (P.left n).nonneg)).trans_lt hc
end Control
end

end Conjectures.Bsd.StepComparison
end
