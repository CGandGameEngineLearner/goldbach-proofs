import Conjectures.Bsd.ShaAvArenaV2ArenaTheory.P05Ports
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P050
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace ArenaTransport.L
open Conjectures.Bsd.ShaAvArenaV2 NSA Pas ShelfModel
open GermKit hiding G
variable {I K : Type} [Field K] {x : LG I}
variable {n r : Hy ℕ} {b : Hy K} {nv rv : I → ℕ} {bv : I → K}

theorem gauge (hn : Scalar x n nv) (hb : Scalar x b bv) (hr : Scalar x r rv) :
    MV x (fun i => Fin (nv i)) (Gauge.Gmat n b r)
      (fun i => (Gauge.rows (bv i) (nv i) (rv i)).map (MonoidAlgebra.single (1 : Gate))) := by
  let s := (support (germEquiv ℕ n)).joint
    ((support (germEquiv K b)).joint (support (germEquiv ℕ r)))
  have j := support_le (d := germEquiv ℕ n) (j := s) (Stage.le_joint_left ..)
  have k := support_le (d := germEquiv K b) (j := s)
    ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))
  have l := support_le (d := germEquiv ℕ r) (j := s)
    ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))
  unfold Gauge.Gmat
  apply from_pay
  exact triple (fun n b r => (Gauge.rows (K := K) b n r).map (MonoidAlgebra.single (1 : Gate)))
    hn hb hr j.choose_spec k.choose_spec l.choose_spec

end ArenaTransport.L

end

/-! A divisibility test on each coefficient of an ordinary state. -/
noncomputable section
namespace ArenaTransport
open Filter OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvJetsComplete

variable {K G T I : Type} [Field K] [Group G]

def Weighted {p : Nat.Primes} (w : FinEmb K p) (z : ℤ) (M : Mat T K G) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ∀ a b g, ‖w ((p.val : K) ^ z * (M a b).coeff g)‖ ≤ 1

omit [Group G] in
theorem Weighted.mono [CharZero K] {p : Nat.Primes} {w : FinEmb K p}
    {z t : ℤ} {M : Mat T K G} (h : Weighted w z M) (e : z ≤ t) : Weighted w t M := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have p0 : (p.val : K) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have pr : (1 : ℝ) ≤ p.val := by exact_mod_cast p.property.one_le
  have hr : ‖w ((p.val : K) ^ (t - z))‖ ≤ 1 := by
    rw [← Int.toNat_of_nonneg (sub_nonneg.mpr e),zpow_natCast,map_pow,norm_pow,
      map_natCast,Pl.cp_norm_p]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ pr)
  intro a b g
  rw [← sub_add_cancel t z,zpow_add₀ p0,mul_assoc,map_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans ((one_mul _).le.trans (h a b g))

theorem Weighted.equiv {H : Type} [Group H] {p : Nat.Primes} {w : FinEmb K p}
    {z : ℤ} {M : Mat T K G} (h : Weighted w z M) (e : G ≃* H) :
    Weighted w z (changeGate e M) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  intro a b g
  rw [changeGate.coeff]
  exact h a b _

theorem diagonal_prime [Fintype T] [DecidableEq T] (p : Nat.Primes) (z : ℤ)
    (M : Mat T K G) (a b : T) (g : G) :
    ((Matrix.diagonal (fun _ : T => MonoidAlgebra.single (1 : G) ((p.val : K) ^ z)) * M)
      a b).coeff g = (p.val : K) ^ z * (M a b).coeff g := by
  classical
  rw [Matrix.diagonal_mul,MonoidAlgebra.coeff_mul,MonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]
  simp
  exact fun h => Or.inr h

namespace L
variable {x : LG I} {A : NSA.Obj.{0}} [NSA.HIdx A]
variable {U : I → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]

theorem MV.weighted {M : Op A K G} {v : ∀ i, Mat (U i) K G}
    {p : Nat.Primes} {w : FinEmb K p} {n : LH ℕ} {a : ℝ} {u : I → ℤ}
    (hs : Typed x A U) (hm : MV x U M v)
    (hk : Scalar x (Op.qExponent n p (-a)) u) (h : Op.DivAt n w a M) :
    ∀ᶠ i in (law x : Filter I), Weighted w (u i) (v i) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have he := (Scalar.fixed x p.val).map₂ hk (fun r t => (r : K) ^ t)
  have hs' := MV.scalar (G := G) hs he
  have hw := (MV.integralAt w hs (MV.mul hs hs' hm)).mp h
  exact hw.mono fun i t r s g => by rw [← diagonal_prime]; exact t r s g
end L
end ArenaTransport

end

noncomputable section
namespace ArenaTransport.R
open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.RFS NSA ShelfModel NSA.Tiny
open GermKit hiding G
variable {I K G : Type} [Field K] [Group G] {x : RG I}
variable {p : Nat.Primes} {w : FinEmb K p} {n : RH ℕ} {a : ℝ} {u : I → ℤ}

theorem Scalar.qScalar (K : Type) [Field K] (hk : Scalar x (qExponent n p a) u) :
    Scalar x (qScalar (K := K) n p a) (fun i => (p.val : K) ^ (u i)) := by
  obtain ⟨j,f,rfl⟩ := g_surj _ x
  apply Scalar.of_rep
  exact zr (zm zk hk.rep)

variable {A : Obj.{0}} [HIdx A] {U : I → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
variable {M : Op A K G} {v : ∀ i, Mat (U i) K G}

theorem MV.of_weighted (hs : Typed x A U) (hm : MV x U M v)
    (hk : Scalar x (qExponent n p (-a)) u)
    (h : ∀ᶠ i in (law x : Filter I), Weighted w (u i) (v i)) :
    Op.DivAt n w a M := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  have ht := MV.scalar (G := G) hs (hk.qScalar K)
  apply (MV.integralAt w hs (MV.mul hs ht hm)).mpr
  exact h.mono fun i t r s g => by rw [diagonal_prime]; exact t r s g

theorem MV.enlarge [CharZero K] (hs : Typed x A U) (hm : MV x U M v)
    {k : RH ℤ} (hk : Scalar x k u) (e : k ≤ qExponent n p (-a))
    (h : ∀ᶠ i in (law x : Filter I), Weighted w (u i) (v i)) :
    Op.DivAt n w a M := by
  obtain ⟨z,f,t⟩ := scalar_collect x (qExponent n p (-a))
  apply MV.of_weighted (hs.refine f) (hm.refine f) t
  have ht : ∀ᶠ j in (law z : Filter (I × ℤ)), Weighted w (u j.1) (v j.1) :=
    law_ev_map.mp (show ∀ᶠ i in (law (GermKit.G.map Prod.fst z) : Filter I), Weighted w (u i) (v i) by
      rw [f]; exact h)
  exact (ht.and (((hk.refine f).le t).mp e)).mono fun _ i => i.1.mono i.2

end ArenaTransport.R

end

/-! The additive exponent in each model is chosen independently.
A strict inequality between requested precisions suffices. -/
noncomputable section
namespace ArenaTransport
open OAI.NumberTheory Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvJetsComplete

def Margin (r : RH ℕ) (p : Nat.Primes) (a b : ℝ) :=
  ∀ t : RH ℤ, RankCircuits.NSA.HasSt
    (RankCircuits.NSA.hintCast (α := ℝ) t / RankCircuits.NSA.hnatCast r)
      (-a / Real.log p.val) → t ≤ RFS.qExponent r p (-b)

namespace Picture
variable {K I : Type} [Field K] [CharZero K] {d : Scripts K} {c : Frame d I}
variable {M : d.Lo} (p : Picture c M)

theorem divAt (large : Growth.Much 2 1 (NSA.hnatToReal d.n))
    {q : Nat.Primes} {w : FinEmb K q} {a b : ℝ}
    (h : Op.DivAt d.n w a M) (gap : Margin d.r q a b) :
    p.Sends (RFS.Op.DivAt d.r w b) := by
  obtain ⟨z,e,hz⟩ := L.scalar_collect c.x (Op.qExponent d.n q (-a))
  apply Frame.Sends.pullback e
  let t := c.pull e
  let r := p.pull e
  have st := Push.st (hz.ireal.div t.hn.nreal) (OpAlg.qExponent_hasSt large q (-a))
  have wt := Push.test (L.MV.weighted t.hs r.val hz h)
  apply (st.both wt).mono
  intro y g hy B u
  obtain ⟨j,hj⟩ := R.scalar_realize y Prod.snd
  have hj' := gap j (g.1 _ (hj.ireal.div hy.hn.nreal))
  exact R.MV.enlarge hy.hs (u.pull e rfl) hj hj' (g.2.mono fun _ a => a.equiv d.e)

end Picture
end ArenaTransport

end

noncomputable section
namespace ArenaTransport.L
open Conjectures.Bsd.ShaAvArenaV2 NSA Pas ShelfModel Jets
open GermKit hiding G
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
variable {I : Type} {x : LG I} {n : Hy ℕ} {v : I → ℕ}
variable (h : Scalar x n v) (u : ParamV) (s : ℝ)

include h

theorem Scalar.pJ (i : pIndex u) :
    Scalar x (pJ u n s i) (fun a => jStdV u (v a) s i) :=
  h.map (fun m => jStdV u m s i)

theorem Scalar.pK :
    Scalar x (pK u n s) (fun a => kStdV u (v a) s) :=
  h.map (fun m => kStdV u m s)

theorem Scalar.band :
    Scalar x (band n s) (fun a => ⌈20 * s * (v a : ℝ)⌉₊) :=
  ((Scalar.fixed x (20 * s)).mul h.nreal).map Nat.ceil

theorem Scalar.coord (d : ℕ) :
    Typed x (HCoordV u d n) (fun a => CoordV u d (v a)) :=
  (fixed_typed x (pGrid u d)).prod ((h.map (fun m => m ^ (u.dim + 1))).fin.prod h.fin)

theorem Scalar.pool :
    Typed x (PoolV u n s) (fun a => PoolStdV u (v a) s) := by
  unfold Typed PoolV
  rw [Obj.token_ofToken,show germEquiv _ n = _ from h,map_comp]

theorem Scalar.port (i : pIndex u) :
    PV x (fun a => PoolStdV u (v a) s) (fun a => RelayV u (v a) s i) (PoolV.port u n s i)
      (fun a => Port.coord (RelayV u (v a) s) i) := by
  unfold PoolV.port
  apply from_pay
  exact single (fun m => Port.coord (RelayV u m s) i) h
    (g_surj ℕ (germEquiv ℕ n)).choose_spec.choose_spec

end ArenaTransport.L

end

noncomputable section
namespace ArenaTransport.L
open Filter Conjectures.Bsd.ShaAvArenaV2 NSA Pas ShelfModel Jets
open GermKit hiding G
variable {I J : Type} {x : LG I} {y : LG J}

theorem paired_eq {X : Type*}
    {z : LG (I × J)} (e : lm Prod.fst z = x) (f : lm Prod.snd z = y)
    {a : I → X} {b : J → X} :
    lm a x = lm b y ↔ ∀ᶠ t in (law z : Filter (I × J)), a t.1 = b t.2 := by
  rw [show lm a x = _ from refine_var e a,show lm b y = _ from refine_var f b]
  exact map_eq

def rowCut {S : Type} {k : ℕ} (p : Port S (Fin k)) (h : ℕ) : S → Prop :=
  fun a => h ≤ (p.get a).val

private theorem rowCut_eq {S T : Type} {k m h g : ℕ}
    {p : Port S (Fin k)} {q : Port T (Fin m)}
    (e : S = T) (a : k = m) (b : h = g) (c : D.mk _ p = D.mk _ q) :
    D.mk _ (rowCut p h) = D.mk _ (rowCut q g) := by
  subst T m g
  rw [dyn_inj c]

theorem rows_congr {S : I → Type} {T : J → Type}
    {k h : I → ℕ} {m g : J → ℕ}
    {p : ∀ i, Port (S i) (Fin (k i))} {q : ∀ j, Port (T j) (Fin (m j))}
    (es : lm S x = lm T y) (ek : lm k x = lm m y) (eh : lm h x = lm g y)
    (ep : lm (fun i => D.mk _ (p i)) x = lm (fun j => D.mk _ (q j)) y) :
    lm (fun i => D.mk _ (rowCut (p i) (h i))) x =
      lm (fun j => D.mk _ (rowCut (q j) (g j))) y := by
  obtain ⟨z,e,f⟩ := pair x y
  apply (paired_eq e f).mpr
  filter_upwards [(paired_eq e f).mp es,(paired_eq e f).mp ek,(paired_eq e f).mp eh,
    (paired_eq e f).mp ep] with u a b c d
  exact rowCut_eq a b c d

variable {A : Obj.{0}} {S : I → Type} {k h : Hy ℕ} {m g : I → ℕ}
variable {p : HP A (HFin k)} {q : ∀ i, Port (S i) (Fin (m i))}

theorem PV.lowRows (hs : Typed x A S) (hk' : Scalar x k m) (hh : Scalar x h g)
    (hp : PV x S (fun i => Fin (m i)) p q) :
    Val x (lowRows p h) (T := fun i => S i → Prop) (fun i => rowCut (q i) (g i)) := by
  let s := (support A.token).joint ((support (germEquiv ℕ k)).joint (support (germEquiv ℕ h)))
  let pα := support_le (d := A.token) (j := s) (Stage.le_joint_left ..)
  let pk := support_le (d := germEquiv ℕ k) (j := s) ((Stage.le_joint_left ..).trans (Stage.le_joint_right ..))
  let ph := support_le (d := germEquiv ℕ h) (j := s) ((Stage.le_joint_right ..).trans (Stage.le_joint_right ..))
  let α := pα.choose; have hα := pα.choose_spec
  let kv := pk.choose; have hk := pk.choose_spec
  let hv := ph.choose
  have hP : (HP A (HFin k)).token = NSA.GermKit.g s (fun r => Port (α r) (Fin (kv r))) := by
    rw [HP, obj₂, Obj.token_ofToken, HFin, Obj.token_ofToken, ← hα, ← hk]; rfl
  let pp := exists_pay ((tok_payload p).trans hP)
  let rp := pp.choose; let pv := pp.choose_spec.choose
  unfold Jets.lowRows
  apply from_pay
  exact rows_congr (x := GermKit.g rp.stage id) (y := x)
    (S := fun i => α (rp i)) (k := fun i => kv (rp i)) (h := fun i => hv (rp i))
    (T := S) (m := m) (g := g) (p := pv) (q := q)
    ((g_reidx rp α).trans (hα.trans hs)) ((g_reidx rp kv).trans (hk.trans hk'))
    ((g_reidx rp hv).trans (ph.choose_spec.trans hh)) (pp.choose_spec.choose_spec.trans hp)

end ArenaTransport.L

end

noncomputable section
namespace ArenaTransport.L
open Conjectures.Bsd.ShaAvArenaV2 NSA Pas ShelfModel Jets
open GermKit hiding G
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
variable {I : Type} {x : LG I} {n m : Hy ℕ} {v w : I → ℕ}
variable {u : ParamV} {K : Amb}

theorem twist (K : Amb) (h : Scalar x n v) (d : ℕ) [NeZero d] (f : pGrid u d → Gate) :
    MV x (fun i => CoordV u d (v i)) (twistV (K := K) u d n f)
      (fun i => Matrix.diagonal (fun r : CoordV u d (v i) => MonoidAlgebra.single (f r.1) (1 : K))) := by
  let : HIdx (HCoordV u d n) := hidxProd (hidxFixed (pGrid u d))
    (hidxProd (hidxHFin (hyMap (fun m => m ^ (u.dim + 1)) n)) (hidxHFin n))
  unfold twistV
  apply MV.control (q := fun _ c => f c.1) (h.coord u d)
  apply from_pay
  exact single (fun j (c : CoordV u d j) => f c.1) h
    (g_surj ℕ (germEquiv ℕ n)).choose_spec.choose_spec

variable [NumberField K] [IsGalois ℚ K] {B : ArenaV u K} (J : ArchKitV B)

theorem tor (h : Scalar x n v) (d : ℕ) (t : pΓ u) :
    MV x (fun i => CoordV u d (v i)) (J.torOp d n t)
      (fun i => (J.tor d (v i) t).map (MonoidAlgebra.single (1 : Gate))) := by
  unfold ArchKitV.torOp
  apply MV.ofMatrix (f := fun i => J.tor d (v i) t) (h.coord u d)
  apply from_pay
  exact single (fun j => J.tor d j t) h (g_surj ℕ (germEquiv ℕ n)).choose_spec.choose_spec

theorem formal (h : Scalar x n v) (k : Scalar x m w) (d : ℕ) (e : Fin u.dim) :
    MV x (fun i => CoordV u d (v i) × Fin (w i)) (J.formalOp d n m e)
      (fun i => (J.formal d (v i) (w i) e).map (MonoidAlgebra.single (1 : Gate))) := by
  let s := (support (germEquiv ℕ n)).joint (support (germEquiv ℕ m))
  have j := support_le (d := germEquiv ℕ n) (j := s) (Stage.le_joint_left ..)
  have l := support_le (d := germEquiv ℕ m) (j := s) (Stage.le_joint_right ..)
  unfold ArchKitV.formalOp
  apply MV.ofMatrix (f := fun i => J.formal d (v i) (w i) e) ((h.coord u d).prod k.fin)
  apply from_pay
  exact double (fun a b => J.formal d a b e) h k j.choose_spec l.choose_spec

end ArenaTransport.L

end
