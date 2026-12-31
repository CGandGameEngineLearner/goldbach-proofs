import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P02Evaluation
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P023
-- SPDX-License-Identifier: Apache-2.0

/-! Identify the two groups of finitely based tape permutations. -/
noncomputable section
namespace ArenaTransport
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2

def readGate (g : Gate) : RFS.Gate where
  perm := g.perm
  finite := by
    obtain ⟨t,h⟩ := g.finite
    exact ⟨t, h.out, h.agree⟩

def writeGate (g : RFS.Gate) : Gate where
  perm := g.perm
  finite := by
    obtain ⟨t,h⟩ := g.finite
    exact ⟨t, h.out, h.agree⟩

def sameTape : Gate ≃* RFS.Gate where
  toFun := readGate
  invFun := writeGate
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable {T K G H : Type} [Field K] [Group G] [Group H]

def changeGate (e : G ≃* H) (M : Mat T K G) : Mat T K H :=
  M.map (MonoidAlgebra.domCongr K K e)

namespace changeGate
variable (e : G ≃* H)
theorem coeff (M : Mat T K G) (a b : T) (g : H) :
    (changeGate e M a b).coeff g = (M a b).coeff (e.symm g) :=
  by simp only [changeGate, Matrix.map_apply, MonoidAlgebra.coeff_domCongr]

theorem reverse (M : Mat T K G) : changeGate e.symm (changeGate e M) = M := by
  ext i j g
  rw [coeff, coeff, MulEquiv.symm_symm, MulEquiv.symm_apply_apply]

theorem zero : changeGate e (0 : Mat T K G) = 0 :=
  Matrix.map_zero _ (map_zero _)

theorem add (M N : Mat T K G) :
    changeGate e (M + N) = changeGate e M + changeGate e N := by
  refine Matrix.ext fun i j => ?_
  exact map_add (MonoidAlgebra.domCongr K K e) (M i j) (N i j)

theorem sub (M N : Mat T K G) :
    changeGate e (M - N) = changeGate e M - changeGate e N := by
  refine Matrix.ext fun i j => ?_
  exact map_sub (MonoidAlgebra.domCongr K K e) (M i j) (N i j)

theorem mul [Fintype T] (M N : Mat T K G) :
    changeGate e (M * N) = changeGate e M * changeGate e N := by
  ext i j
  simp only [changeGate, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

theorem diagonal [DecidableEq T] (f : T → MonoidAlgebra K G) :
    changeGate e (Matrix.diagonal f) =
      Matrix.diagonal (fun i => MonoidAlgebra.domCongr K K e (f i)) := by
  ext i j
  by_cases eq : i = j
  · subst j
    simp [changeGate]
  · simp [changeGate,Matrix.diagonal_apply_ne _ eq]

theorem one [DecidableEq T] : changeGate e (1 : Mat T K G) = 1 := by
  ext i j
  by_cases eq : i = j
  · subst j
    simp [changeGate]
  · simp [changeGate,Matrix.one_apply_ne eq]

theorem control [DecidableEq T] (f : T → G) (a : T → K) :
    changeGate e (Matrix.diagonal fun i => MonoidAlgebra.single (f i) (a i)) =
    Matrix.diagonal fun i => MonoidAlgebra.single (e (f i)) (a i) := by
  rw [diagonal]
  simp only [MonoidAlgebra.domCongr_single]

theorem scalar [DecidableEq T] (a : K) :
    changeGate e (Matrix.diagonal fun _ : T => MonoidAlgebra.single 1 a) =
    Matrix.diagonal (fun _ => MonoidAlgebra.single 1 a) := by
  rw [diagonal]
  simp only [MonoidAlgebra.domCongr_single, map_one]

theorem ofMatrix (M : Matrix T T K) :
    changeGate e (M.map (MonoidAlgebra.single 1)) = M.map (MonoidAlgebra.single 1) := by
  ext i j
  simp only [changeGate, Matrix.map_apply, MonoidAlgebra.domCongr_single, map_one]

theorem rank [Fintype T] (M : Mat T K G) :
    ((changeGate e M).map (fun a => a.coeff 1)).rank = (M.map (fun a => a.coeff 1)).rank := by
  congr 1
  ext i j
  simp only [Matrix.map_apply, coeff, map_one]

theorem house_eq [NumberField K] (M : Mat T K G) : house (changeGate e M) = house M := by
  unfold house
  congr 1
  ext c
  simp only [Set.mem_ofPred, coeff]
  refine and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  constructor
  · intro h g w
    simpa only [MulEquiv.symm_apply_apply] using h (e g) w
  exact fun h g => h (e.symm g)

end changeGate
end ArenaTransport

end

/-!
The two ordinary ports store the same getter and update function.
The proof components give no additional choices.
-/
noncomputable section
namespace ArenaTransport
open OAI.NumberTheory.RankCircuits
open Conjectures.Bsd.ShaAvArenaV2.Pas (Port)
variable {S A B : Type}

def readPort (p : Port S A) : Pas.Port S A :=
  ⟨p.get, p.put, p.get_put, p.put_get, p.put_put⟩

def writePort (p : Pas.Port S A) : Port S A :=
  ⟨p.get, p.put, p.get_put, p.put_get, p.put_put⟩

theorem write_read (p : Port S A) : writePort (readPort p) = p := rfl
theorem read_write (p : Pas.Port S A) : readPort (writePort p) = p := rfl

theorem readPort_sub (p : Port S A) (q : Port A B) :
    readPort (p.sub q) = (readPort p).sub (readPort q) := rfl

theorem readPort_fst : readPort (Port.fst : Port (A × B) A) = Pas.Port.fst := rfl
theorem readPort_snd : readPort (Port.snd : Port (A × B) B) = Pas.Port.snd := rfl

theorem readPort_coord {ι : Type} [DecidableEq ι] (T : ι → Type) (i : ι) :
    readPort (Port.coord T i) = Pas.Port.coord T i := rfl

theorem finitePort [Finite S] [Finite A] : Finite (Port S A) := by
  let enc : Port S A → (S → A) × (S → A → S) := fun p => (p.get,p.put)
  apply Finite.of_injective enc
  rintro ⟨g,u,h,i,j⟩ ⟨g',u',h',i',j'⟩ e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rfl

theorem changeGate.infM {G H K : Type} [Field K] [Group G] [Group H]
    (e : G ≃* H) (p : Port S A) (v : Mat A K G) :
    changeGate e (p.infM v) = (readPort p).infM (changeGate e v) := by
  classical
  refine Matrix.ext fun a b => ?_
  change MonoidAlgebra.domCongr K K e (if p.Fiber a b then v (p.get a) (p.get b) else 0) =
    if p.Fiber a b then MonoidAlgebra.domCongr K K e (v (p.get a) (p.get b)) else 0
  split <;> simp

end ArenaTransport

end

noncomputable section
namespace ArenaTransport.R
open Filter OAI.NumberTheory.RankCircuits NSA ShelfModel NSA.Tiny
open GermKit hiding G
variable {I K : Type} {x : RG I} {S A : Obj.{0}} {T U : I → Type}
variable {M N : HMatrix S S K} {v w : ∀ i, Matrix (T i) (T i) K}

theorem Typed.matrix (h : Typed x S T) (k : Typed x A U) (α : Type) :
    Typed x (HMatrix S A α) (fun i => Matrix (T i) (U i) α) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Typed.of_rep
  exact repMatrix α h.rep k.rep

abbrev HM (x : RG I) (T : I → Type) (M : HMatrix S S K) (v : ∀ i, Matrix (T i) (T i) K) :=
  Val x M (T := fun i => Matrix (T i) (T i) K) v

theorem HM.zero [Zero K] (hs : Typed x S T) :
    HM x T (0 : HMatrix S S K) (fun _ => 0) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Val.of_rep
  exact zr (zm (zm zk hs.rep) hs.rep)

theorem HM.add [Add K] (hs : Typed x S T) (h : HM x T M v) (k : HM x T N w) :
    HM x T (M + N) (fun i => v i + w i) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Val.of_rep
  exact zr (zm (zm (zm (zm zk hs.rep) hs.rep) h.rep) k.rep)

theorem HM.sub [Sub K] (hs : Typed x S T) (h : HM x T M v) (k : HM x T N w) :
    HM x T (M - N) (fun i => v i - w i) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Val.of_rep
  exact zr (zm (zm (zm (zm zk hs.rep) hs.rep) h.rep) k.rep)

theorem HM.one [Zero K] [One K] [HIdx S] [∀ i, DecidableEq (T i)] (hs : Typed x S T) :
    HM x T (1 : HMatrix S S K) (fun _ => 1) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Val.of_rep
  exact zr (zm (zm zk hs.rep) hs.idxD.rep)

theorem HM.mul [Semiring K] [HIdx S] [∀ i, Fintype (T i)]
    (hs : Typed x S T) (h : HM x T M v) (k : HM x T N w) :
    HM x T (M * N) (fun i => v i * w i) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Val.of_rep
  exact zr (zm (zm (zm (zm (zm (zm zk hs.rep) hs.rep) hs.rep) hs.idxF.rep) h.rep) k.rep)

end ArenaTransport.R

end

noncomputable section
namespace ArenaTransport.R
open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.RFS NSA ShelfModel NSA.Tiny Pas
open GermKit hiding G
variable {I K G : Type} [Field K] {x : RG I} {S : Obj.{0}} {T : I → Type}

abbrev MV (x : RG I) (T : I → Type) (M : Op S K G) (v : ∀ i, Mat (T i) K G) :=
  Val x M (T := fun i => Mat (T i) K G) v

theorem Typed.op (h : Typed x S T) (K G : Type) [Field K] :
    Typed x (opObj S K G) (fun i => Mat (T i) K G) :=
  h.matrix h (MonoidAlgebra K G)

variable {M : Op S K G} {v : ∀ i, Mat (T i) K G}

theorem MV.coeff {a b : S} {t : Hy G} {r s : ∀ i, T i} {u : I → G}
    (hs : Typed x S T) (h : MV x T M v) (ha : Val x a r) (hb : Val x b s)
    (ht : Scalar x t u) : Scalar x (M.coeff a b t) (fun i => (v i (r i) (s i)).coeff (u i)) := by
  obtain ⟨j,f,rfl⟩ := g_surj _ x
  apply Scalar.of_rep
  exact zr (zm (zm (zm (zm (zm zk hs.rep) h.rep) ha.rep) hb.rep) ht.rep)

theorem MV.integral (hs : Typed x S T) (h : MV x T M v) :
    M.Integral ↔ ∀ᶠ i in (law x : Filter I), ∀ r s g, IsIntegral ℤ ((v i r s).coeff g) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply of_tr
  exact zq (zm (zm zk hs.rep) h.rep)

theorem MV.integralAt {p : Nat.Primes} (w : FinEmb K p) (hs : Typed x S T) (h : MV x T M v) :
    let _ : Fact p.val.Prime := ⟨p.property⟩
    M.IntegralAt w ↔ ∀ᶠ i in (law x : Filter I), ∀ r s g, ‖w ((v i r s).coeff g)‖ ≤ 1 := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  let _ : Fact p.val.Prime := ⟨p.property⟩
  apply of_tr
  exact zq (zm (zm zk hs.rep) h.rep)

theorem MV.supported (t : Set G) (hs : Typed x S T) (h : MV x T M v) :
    M.Supported t ↔ ∀ᶠ i in (law x : Filter I), ∀ r s g, (v i r s).coeff g ≠ 0 → g ∈ t := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply of_tr
  exact zq (zm (zm zk hs.rep) h.rep)

theorem MV.house [NumberField K] (hs : Typed x S T) (h : MV x T M v) :
    Scalar x M.logHouse (fun i => ArenaTransport.house (v i)) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Scalar.of_rep
  exact zr (zm (zm zk hs.rep) h.rep)

variable [Group G]

theorem MV.ofMatrix {P : HMatrix S S K} {f : ∀ i, Matrix (T i) (T i) K}
    (hs : Typed x S T) (hp : Val x P (T := fun i => Matrix (T i) (T i) K) f) :
    MV x T (Op.ofMatrix (G := G) P) (fun i => (f i).map (MonoidAlgebra.single (1 : G))) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Val.of_rep
  exact zr (zm (zm zk hs.rep) hp.rep)

variable [HIdx S]

theorem MV.rawRank [∀ i, Fintype (T i)] (hs : Typed x S T) (h : MV x T M v) :
    Scalar x M.rawRank (fun i => ((v i).map (fun a => a.coeff 1)).rank) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Scalar.of_rep
  exact zr (zm (zm (zm zk hs.rep) hs.idxF.rep) h.rep)

variable [∀ i, DecidableEq (T i)]

theorem MV.gate (hs : Typed x S T) (b : G) :
    MV x T (Op.gate (S := S) (K := K) b)
      (fun i => Matrix.diagonal (fun _ : T i => MonoidAlgebra.single b (1 : K))) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Val.of_rep
  exact zr (zm (zm zk hs.rep) hs.idxD.rep)

theorem MV.scalar {t : Hy K} {u : I → K} (hs : Typed x S T) (ht : Scalar x t u) :
    MV x T (Op.scalar (S := S) (G := G) t)
      (fun i => Matrix.diagonal (fun _ : T i => MonoidAlgebra.single (1 : G) (u i))) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Val.of_rep
  exact zr (zm (zm (zm zk hs.rep) hs.idxD.rep) ht.rep)

open Classical in
theorem MV.mask {p : IPred S} {q : ∀ i, T i → Prop}
    (hs : Typed x S T) (hp : Val x p (T := fun i => T i → Prop) q) :
    MV x T (Op.mask (K := K) (G := G) p)
      (fun i => Matrix.diagonal (fun r : T i => if q i r then 1 else 0)) := by
  obtain ⟨j,a,rfl⟩ := g_surj _ x
  apply Val.of_rep
  exact zr (zm (zm (zm zk hs.rep) hs.idxD.rep) hp.rep)

end ArenaTransport.R

end

noncomputable section
namespace ArenaTransport
open Filter

namespace changeGate
variable {T K G H : Type} [Field K] [Group G] [Group H] [Fintype T] [DecidableEq T]
variable (e : G ≃* H) {M : Mat T K G}

theorem unit (u : IsUnit M) : IsUnit (changeGate e M) := by
  refine ⟨⟨changeGate e M,changeGate e (Ring.inverse M), ?_, ?_⟩,rfl⟩
  · rw [← mul, Ring.mul_inverse_cancel _ u, one]
  · rw [← mul, Ring.inverse_mul_cancel _ u, one]

theorem inverse (M : Mat T K G) :
    changeGate e (Ring.inverse M) = Ring.inverse (changeGate e M) := by
  by_cases h : IsUnit M
  · apply (unit e h).mul_left_cancel
    rw [← mul, Ring.mul_inverse_cancel _ h, one, Ring.mul_inverse_cancel _ (unit e h)]
  · have hn : ¬ IsUnit (changeGate e M) := by
      intro hu
      exact h (reverse e M ▸ unit e.symm hu)
    rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ hn, zero]

end changeGate

namespace L
open Conjectures.Bsd.ShaAvArenaV2 NSA
variable {I K G : Type} [Field K] [Group G] {x : LG I} {S : Obj.{0}} {T : I → Type}
variable [HIdx S] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
variable {M N : Op S K G} {v w : ∀ i, Mat (T i) K G}

theorem MV.unit (hs : Typed x S T) (h : MV x T M v) :
    IsUnit M ↔ ∀ᶠ i in (law x : Filter I), IsUnit (v i) := by
  constructor
  · intro hu
    obtain ⟨z,ez,k⟩ := (hs.op K G).collect (Ring.inverse M)
    have f := hs.refine ez
    have a := h.refine ez
    have u := ((MV.mul f a k).eq (MV.one f)).mp (Ring.mul_inverse_cancel _ hu)
    have w := ((MV.mul f k a).eq (MV.one f)).mp (Ring.inverse_mul_cancel _ hu)
    rw [← ez, law_ev_map]
    exact (u.and w).mono fun i hi => ⟨⟨_,i.2,hi.1,hi.2⟩,rfl⟩
  · intro hu
    obtain ⟨N,k⟩ := (hs.op K G).realize (fun i => Ring.inverse (v i))
    refine ⟨⟨M,N,?_,?_⟩,rfl⟩
    · exact ((MV.mul hs h k).eq (MV.one hs)).mpr
        (hu.mono fun _ hi => Ring.mul_inverse_cancel _ hi)
    · exact ((MV.mul hs k h).eq (MV.one hs)).mpr
        (hu.mono fun _ hi => Ring.inverse_mul_cancel _ hi)

theorem MV.inverse (hs : Typed x S T) (h : MV x T M v) :
    MV x T (Ring.inverse M) (fun i => Ring.inverse (v i)) := by
  by_cases hu : IsUnit M
  · obtain ⟨N,k⟩ := (hs.op K G).realize (fun i => Ring.inverse (v i))
    have e : M * N = 1 := ((MV.mul hs h k).eq (MV.one hs)).mpr
      (((MV.unit hs h).mp hu).mono fun _ hi => Ring.mul_inverse_cancel _ hi)
    have r : Ring.inverse M = N := hu.mul_left_cancel ((Ring.mul_inverse_cancel _ hu).trans e.symm)
    rw [r]
    exact k
  · have ne : ∀ᶠ i in (law x : Filter I), ¬ IsUnit (v i) :=
      Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp (mt (MV.unit hs h).mpr hu))
    rw [Ring.inverse_non_unit _ hu]
    exact (MV.zero hs).change (ne.mono fun _ hi => (Ring.inverse_non_unit _ hi).symm)

end L

namespace R
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RFS NSA
variable {I K G : Type} [Field K] [Group G] {x : RG I} {S : Obj.{0}} {T : I → Type}
variable [HIdx S] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
variable {M N : Op S K G} {v w : ∀ i, Mat (T i) K G}

omit [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
theorem MV.zero (hs : Typed x S T) : MV x T (0 : Op S K G) (fun _ => 0) :=
  HM.zero hs

omit [∀ i, Fintype (T i)] in
theorem MV.one (hs : Typed x S T) : MV x T (1 : Op S K G) (fun _ => 1) :=
  HM.one hs

omit [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
theorem MV.add (hs : Typed x S T) (h : MV x T M v) (k : MV x T N w) :
    MV x T (M + N) (fun i => v i + w i) := HM.add hs h k

omit [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
theorem MV.sub (hs : Typed x S T) (h : MV x T M v) (k : MV x T N w) :
    MV x T (M - N) (fun i => v i - w i) := HM.sub hs h k

omit [∀ i, DecidableEq (T i)] in
theorem MV.mul (hs : Typed x S T) (h : MV x T M v) (k : MV x T N w) :
    MV x T (M * N) (fun i => v i * w i) := HM.mul hs h k

theorem MV.unit (hs : Typed x S T) (h : MV x T M v) :
    IsUnit M ↔ ∀ᶠ i in (law x : Filter I), IsUnit (v i) := by
  constructor
  · intro hu
    obtain ⟨z,ez,k⟩ := (hs.op K G).collect (Ring.inverse M)
    have f := hs.refine ez
    have a := h.refine ez
    have u := ((MV.mul f a k).eq (MV.one f)).mp (Ring.mul_inverse_cancel _ hu)
    have w := ((MV.mul f k a).eq (MV.one f)).mp (Ring.inverse_mul_cancel _ hu)
    rw [← ez, law_ev_map]
    exact (u.and w).mono fun i hi => ⟨⟨_,i.2,hi.1,hi.2⟩,rfl⟩
  · intro hu
    obtain ⟨N,k⟩ := (hs.op K G).realize (fun i => Ring.inverse (v i))
    refine ⟨⟨M,N,?_,?_⟩,rfl⟩
    · exact ((MV.mul hs h k).eq (MV.one hs)).mpr
        (hu.mono fun _ hi => Ring.mul_inverse_cancel _ hi)
    · exact ((MV.mul hs k h).eq (MV.one hs)).mpr
        (hu.mono fun _ hi => Ring.inverse_mul_cancel _ hi)

theorem MV.inverse (hs : Typed x S T) (h : MV x T M v) :
    MV x T (Ring.inverse M) (fun i => Ring.inverse (v i)) := by
  by_cases hu : IsUnit M
  · obtain ⟨N,k⟩ := (hs.op K G).realize (fun i => Ring.inverse (v i))
    have e : M * N = 1 := ((MV.mul hs h k).eq (MV.one hs)).mpr
      (((MV.unit hs h).mp hu).mono fun _ hi => Ring.mul_inverse_cancel _ hi)
    have r : Ring.inverse M = N := hu.mul_left_cancel ((Ring.mul_inverse_cancel _ hu).trans e.symm)
    rw [r]
    exact k
  · have ne : ∀ᶠ i in (law x : Filter I), ¬ IsUnit (v i) :=
      Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp (mt (MV.unit hs h).mpr hu))
    rw [Ring.inverse_non_unit _ hu]
    exact (MV.zero hs).change (ne.mono fun _ hi => (Ring.inverse_non_unit _ hi).symm)

end R

end ArenaTransport

end

/-!
Fix a pair of scripts, and identify the ordinary gate groups. The two
scripts retain their own internal objects and ring structures. A frame
records a common finite description of their dimensions. A picture
adds the ordinary matrices of a particular left operator.
-/
noncomputable section
namespace ArenaTransport
open Filter OAI.NumberTheory
open Conjectures.Bsd.ShaAvArenaV2

structure Scripts (K : Type) [Field K] where
  S : NSA.Obj.{0}
  U : RankCircuits.NSA.Obj.{0}
  [ls : NSA.HIdx S]
  [rs : RankCircuits.NSA.HIdx U]
  n : LH ℕ
  r : RH ℕ
  e : Gate ≃* RFS.Gate

instance scriptsLeftIndex {K : Type} [Field K] (d : Scripts K) : NSA.HIdx d.S := d.ls
instance scriptsRightIndex {K : Type} [Field K] (d : Scripts K) : RankCircuits.NSA.HIdx d.U := d.rs

variable {K I J : Type} [Field K] {d : Scripts K}
abbrev Scripts.Lo (d : Scripts K) := Op d.S K Gate
abbrev Scripts.Hi (d : Scripts K) := RFS.Op d.U K RFS.Gate

structure Frame (d : Scripts K) (I : Type) where
  x : LG I
  m : I → ℕ
  n : I → ℕ
  hs : L.Typed x d.S (fun i => Fin (m i))
  hn : L.Scalar x d.n n
  more : RG I → Prop := fun _ => True

namespace Frame
variable (c : Frame d I)
abbrev Index (i : I) := Fin (c.m i)
abbrev Table (i : I) := Mat (c.Index i) K Gate

structure Fits (y : RG I) : Prop where
  hs : R.Typed y d.U c.Index
  hn : R.Scalar y d.r c.n
  extra : c.more y

def Sends (P : RG I → Prop) := Push c.x fun y => c.Fits y → P y

def pull {z : LG J} {f : J → I} (eq : lm f z = c.x) : Frame d J where
  x := z
  m := fun j => c.m (f j)
  n := fun j => c.n (f j)
  hs := c.hs.refine eq
  hn := c.hn.refine eq
  more := fun t => c.more (rm f t)

variable {c}
theorem Fits.pull {y : RG I} (h : c.Fits y) {z : LG J} {f : J → I}
    (eq : lm f z = c.x) {t : RG J} (e : rm f t = y) : (c.pull eq).Fits t :=
  ⟨h.hs.refine e, h.hn.refine e, (congrArg c.more e).mpr h.extra⟩

namespace Sends
variable {P Q : RG I → Prop}
theorem of_push (h : Push c.x P) : c.Sends P := h.mono fun _ hy _ => hy

theorem use (h : c.Sends P) {y : RG I} (he : L.law c.x = R.law y) (hy : c.Fits y) :
    P y := Push.use h he hy

theorem pure (h : ∀ y, c.Fits y → P y) : c.Sends P := Push.pure h

theorem mono (h : c.Sends P) (k : ∀ y, c.Fits y → P y → Q y) : c.Sends Q :=
  Push.mono h fun y u hy => k y hy (u hy)

theorem both (h : c.Sends P) (k : c.Sends Q) : c.Sends fun y => P y ∧ Q y :=
  (Push.both h k).mono fun _ u hy => ⟨u.1 hy,u.2 hy⟩

theorem all {A : Type*} [Countable A] {F : A → RG I → Prop}
    (h : ∀ a, c.Sends (F a)) : c.Sends fun y => ∀ a, F a y :=
  (Push.all (x := c.x) (A := A) (U := fun a y => c.Fits y → F a y) h).mono
    fun _ u hy a => u a hy

theorem pullback {z : LG J} {f : J → I} (eq : lm f z = c.x)
    (h : (c.pull eq).Sends (fun t => P (rm f t))) : c.Sends P := by
  apply (Push.extend eq h).mono
  rintro y ⟨t,rfl,h⟩ hy
  exact h (hy.pull eq rfl)

end Sends
end Frame

structure Picture {d : Scripts K} (c : Frame d I) (M : d.Lo) where
  v : ∀ i, c.Table i
  val : L.MV c.x c.Index M v

namespace Picture
variable {c : Frame d I} {M N : d.Lo} (p : Picture c M)

def Shows (y : RG I) (B : d.Hi) :=
  R.MV y c.Index B (fun i => changeGate d.e (p.v i))

def Sends (P : d.Hi → Prop) :=
  c.Sends fun y => ∀ B, p.Shows y B → P B

def pull {z : LG J} {f : J → I} (eq : lm f z = c.x) : Picture (c.pull eq) M where
  v := fun j => p.v (f j)
  val := p.val.refine eq

theorem realize {y : RG I} (hy : c.Fits y) : ∃ B, p.Shows y B :=
  (hy.hs.op K RFS.Gate).realize (fun i => changeGate d.e (p.v i))

theorem collect (c : Frame d I) (M : d.Lo) :
    ∃ z : LG (Σ i, c.Table i), ∃ e : lm Sigma.fst z = c.x,
      Nonempty (Picture (c.pull e) M) := by
  obtain ⟨z,e,hz⟩ := (c.hs.op K Gate).collect M
  exact ⟨z,e,⟨⟨fun j => j.2,hz⟩⟩⟩

theorem family (c : Frame d I) {A : Type} [Finite A] (M : A → d.Lo) :
    ∃ z : LG (Σ i, A → c.Table i), ∃ e : lm Sigma.fst z = c.x,
      ∀ a, Nonempty (Picture (c.pull e) (M a)) := by
  obtain ⟨z,e,hz⟩ := (c.hs.op K Gate).collectAll (fun _ => 0) M
  exact ⟨z,e,fun a => ⟨⟨fun j => j.2 a,hz a⟩⟩⟩

variable {p} {y : RG I} {B : d.Hi}

theorem Shows.pull (h : p.Shows y B) {z : LG J} {f : J → I}
    (eq : lm f z = c.x) {t : RG J} (e : rm f t = y) : (p.pull eq).Shows t B :=
  R.Val.refine h e

theorem Shows.unique {C : d.Hi} (h : p.Shows y B) (k : p.Shows y C) : B = C :=
  (R.Val.eq h k).mpr (.of_forall fun _ => rfl)

end Picture
end ArenaTransport

end
