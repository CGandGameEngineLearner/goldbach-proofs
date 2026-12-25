import Mathlib
import Conjectures.Bsd.ClosurePatchShaFaithful

/- Every part of this bundle is settled by an obstruction in the exported
   signatures. The phase and wild automorphism steps are taken from the merged
   modules Conjectures.Bsd.ClosureShaSeedApproxTheory, ClosureShaArchTheory and
   ClosureShaActivationTheory (Apache-2.0), which adapt
   openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   1. Invites fixes the precision n = QN 1000000000 and bounds the spectators by
      Cloud 650000000 = Q 650000000, while Room asks n ^ 2 to be at most the
      number of spectators. No script satisfies both.
   2. A meter on flags of rate one is impossible, hence there is no Ops.Site.
   3. The metric identity of Geo at the archimedean worlds fails for a wild
      automorphism of the complex numbers, hence there is no Geo. -/

namespace BridgeObstruction.SeedSide

open Conjectures.Bsd.ShaSeedMainMega
open Conjectures.Bsd.ShaSeedMainMega.EC

theorem theta_period (t z : ℂ) : thetaFn t (z + 2) = thetaFn t z := by
  have h : Function.Periodic exQ 1 := fun a => by
    simp only [exQ, mul_add, mul_one, tatePeriod, Complex.exp_periodic _]
  rw [thetaFn, thetaFn, show -((z + 2) / 2) = -(z / 2) - 1 by ring, h.sub_eq,
      show t - (z + 2) = t - z - 1 - 1 by ring, h.sub_eq, h.sub_eq,
      show z + 2 = z + 1 + 1 by ring, h, h]

theorem phase_unit (E : Geo) (w : World) (t : ℝ) :
    w.v (Complex.exp ((t : ℂ) * Complex.I)) = 1 := by
  -- The two lifts have the same nonzero image on the torus.
  let v := t / (2 * Real.pi)
  let x := Z.mk (1 / 2) v
  let y := Z.mk (1 / 2 + 1 + 1) v
  have hp : pr y = pr x :=
    Prod.ext ((AddCircle.coe_add_period _ _).trans (AddCircle.coe_add_period _ _)) rfl
  have hx : pr x ≠ 0 := fun h =>
    (by norm_num : (1 / 2 : ℝ) ≠ 0)
      ((AddCircle.coe_eq_zero_iff_of_mem_Ico
        (by norm_num : (1 / 2 : ℝ) ∈ Set.Ico 0 1)).mp (congrArg (fun P : Pt => P.1) h))
  have hpos := lt_of_lt_of_le
    (div_pos one_pos (Nat.cast_pos.mpr E.Cgeo_pos : (0 : ℝ) < E.Cgeo)) (E.x_metric w (pr x) hx).1
  have hd : E.delta w (pr x) ≠ 0 := fun h => by simp [h] at hpos
  have hn : w.v (E.T.sigma x) ≠ 0 := by simp [E.metric, hd, Real.exp_ne_zero]
  -- The theta and gauge factors agree, leaving exactly the prescribed phase.
  have hc : E.T.coord y = E.T.coord x + 2 := by
    simp [Theta.coord, x, y, Z.mk, Z.u, Z.v]
    ring
  have hv : (v : ℂ) * (2 * (Real.pi : ℂ)) = t := by
    exact_mod_cast (div_mul_cancel₀ t (by positivity : 2 * Real.pi ≠ 0))
  have ha : (Z.v y : ℂ) * E.T.coord y * (Real.pi * Complex.I) =
      (Z.v x : ℂ) * E.T.coord x * (Real.pi * Complex.I) + (t : ℂ) * Complex.I := by
    rw [hc, show Z.v y = v from rfl, show Z.v x = v from rfl, ← hv]
    ring
  have hs : E.T.sigma y = E.T.sigma x * Complex.exp ((t : ℂ) * Complex.I) := by
    rw [Theta.sigma, Theta.sigma, ha, Complex.exp_add, hc, theta_period, hp]
    ring
  have he := E.metric w y
  rw [hp, ← E.metric w x, hs, map_mul] at he
  exact mul_left_cancel₀ hn (he.trans (mul_one _).symm)

theorem arch_phase_exists :
    ∃ v ∈ Set.Ioo (0 : ℝ) 1,
      Transcendental ℚ (Complex.exp (↑(v * Real.pi) * Complex.I)) := by
  let f (v : ℝ) := Complex.exp (↑(v * Real.pi) * Complex.I)
  have hi : Set.InjOn f (Set.Ioo 0 1) := by
    intro x hx y hy h
    have hx' : 0 < x * Real.pi := mul_pos hx.1 Real.pi_pos
    have hy' : 0 < y * Real.pi := mul_pos hy.1 Real.pi_pos
    have hx'' : x * Real.pi < Real.pi := mul_lt_of_lt_one_left Real.pi_pos hx.2
    have hy'' : y * Real.pi < Real.pi := mul_lt_of_lt_one_left Real.pi_pos hy.2
    have he := Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (x := (↑(x * Real.pi) : ℂ) * Complex.I)
      (y := (↑(y * Real.pi) : ℂ) * Complex.I)
      (by simp [Complex.mul_im]; linarith)
      (by simpa [Complex.mul_im] using hx''.le)
      (by simp [Complex.mul_im]; linarith)
      (by simpa [Complex.mul_im] using hy''.le) h
    apply mul_right_cancel₀ Real.pi_pos.ne'
    simpa [Complex.mul_im] using congrArg Complex.im he
  by_contra hn
  have hm : Set.MapsTo f (Set.Ioo 0 1) {z : ℂ | IsAlgebraic ℚ z} := by
    intro x hx
    exact Classical.byContradiction fun h => hn ⟨x, hx, h⟩
  have hc := hm.countable_of_injOn hi (Algebraic.countable ℚ ℂ)
  have hz := hc.measure_zero MeasureTheory.volume
  simp [Real.volume_Ioo] at hz

theorem arch_move_phase (z : ℂ) (hz : Transcendental ℚ z) :
    ∃ g : ℂ ≃+* ℂ, g z = 3 - z := by
  classical
  have hs : AlgebraicIndepOn ℚ id ({z} : Set ℂ) := by
    rw [AlgebraicIndepOn, algebraicIndependent_singleton_iff
      (⟨z, Set.mem_singleton z⟩ : ↥({z} : Set ℂ))]
    exact hz
  obtain ⟨s, hsub, hb⟩ := exists_isTranscendenceBasis_superset hs
  let i : s := ⟨z, hsub (Set.mem_singleton z)⟩
  let f : MvPolynomial s ℚ →ₐ[ℚ] MvPolynomial s ℚ :=
    MvPolynomial.aeval (fun j => 3 - MvPolynomial.X j)
  have hX (j : s) : f (MvPolynomial.X j) = 3 - MvPolynomial.X j :=
    MvPolynomial.aeval_X (fun k : s => 3 - (MvPolynomial.X k : MvPolynomial s ℚ)) j
  have hf : f.comp f = AlgHom.id ℚ (MvPolynomial s ℚ) := by
    apply MvPolynomial.algHom_ext
    intro j
    change f (f (MvPolynomial.X j)) = MvPolynomial.X j
    rw [hX, map_sub, map_ofNat f 3, hX, sub_sub_cancel]
  let p := AlgEquiv.ofAlgHom f f hf hf
  let a := hb.1.aevalEquiv
  let e := ((a.symm.trans p).trans a).toRingEquiv
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hb
  let b := a (MvPolynomial.X i)
  have hbz : algebraMap (Algebra.adjoin ℚ (Set.range ((↑) : s → ℂ))) ℂ b = z := by
    exact (hb.1.algebraMap_aevalEquiv (MvPolynomial.X i)).trans
      (MvPolynomial.aeval_X _ i)
  have heb : e b = 3 - b := by
    change a (f (a.symm (a (MvPolynomial.X i)))) = 3 - a (MvPolynomial.X i)
    rw [AlgEquiv.symm_apply_apply, hX, map_sub, map_ofNat a 3]
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e b
  rw [heb, map_sub, map_ofNat, hbz] at h
  exact h

theorem no_geo (E : Geo) : False := by
  obtain ⟨v, _, ht⟩ := arch_phase_exists
  obtain ⟨g, hg⟩ := arch_move_phase _ ht
  have h := phase_unit E (.inf g) (v * Real.pi)
  change ‖g (Complex.exp (↑(v * Real.pi) * Complex.I))‖ = 1 at h
  rw [hg] at h
  have hz : ‖Complex.exp (↑(v * Real.pi) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hb := norm_add_le (3 - Complex.exp (↑(v * Real.pi) * Complex.I))
    (Complex.exp (↑(v * Real.pi) * Complex.I))
  rw [sub_add_cancel, h, hz, Complex.norm_ofNat] at hb
  norm_num at hb

end BridgeObstruction.SeedSide

namespace BridgeObstruction.NsaSide

open Filter
open Conjectures.Bsd.NsaShaMega
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.NsaShaMega.NSA Conjectures.Bsd.NsaShaMega.ScaleSeq

theorem meter_false {X : Type 1} [Flags X] (m : Meter X) (hr : rate X = 1) : False := by
  let swapBits (a b : ℕ) : Gate :=
    { perm :=
        { toFun := fun x i => x (Equiv.swap a b i)
          invFun := fun x i => x ((Equiv.swap a b).symm i)
          left_inv := fun x => funext fun i =>
            congrArg x ((Equiv.swap a b).apply_symm_apply i)
          right_inv := fun x => funext fun i =>
            congrArg x ((Equiv.swap a b).symm_apply_apply i) }
      finite := by
        refine ⟨{a, b}, ?_, ?_⟩
        · intro x i hi
          change x (Equiv.swap a b i) = x i
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          rw [Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]
        · intro x y hxy i hi
          apply hxy (Equiv.swap a b i)
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
          rcases hi with rfl | rfl
          · exact Or.inr (Equiv.swap_apply_left _ _)
          · exact Or.inl (Equiv.swap_apply_right _ _) }
  have agree_one (i : ℕ) (x y : TapeBits) :
      Agree (↑({i} : Finset ℕ)) x y ↔ x i = y i := by
    simp [Agree]
  have move (k : Gate) (i j : ℕ) (hk : ∀ x : TapeBits, k x j = x i) :
      gateAct m.action k (m.dial (ones {i})) = m.dial (ones {j}) := by
    apply m.pos
    intro x y
    rw [agree_one, agree_one, hk, hk]
  have compose (g h : Gate) (x : X) :
      gateAct m.action (g * h) x = gateAct m.action g (gateAct m.action h x) := by
    unfold gateAct
    rw [map_mul]
    exact (m.action h).toPush.push_comp (Y := X) (Z := X) (m.action g).toPush x
  let g := swapBits 0 1
  let h := swapBits 1 2
  have eq := move (g * h) 0 2 (fun _ => rfl)
  rw [compose, move h 0 0 (fun _ => rfl), move g 0 1 (fun _ => rfl)] at eq
  have hd := m.dial_dist_sq (ones {1}) (ones {2})
  rw [eq, dist_self, hr, one_mul, zero_pow (by decide : 2 ≠ 0)] at hd
  have hv : 0 < varianceBits (ones {1} - ones {2}) := by
    have hval : (ones {1} - ones {2}) 1 = 1 := by
      simp [ones, Finsupp.single_apply]
    unfold varianceBits
    refine mul_pos (Real.log_pos (by norm_num)) (Finset.sum_pos'
      (fun _ _ => sq_nonneg _) ⟨1, Finsupp.mem_support_iff.mpr ?_, ?_⟩)
    · rw [hval]
      exact one_ne_zero
    · rw [hval, one_pow]
      exact one_pos
  exact hv.ne hd

theorem site_false [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
    (s : Ops.Site w B) : False := by
  letI := s.rankLat
  exact meter_false s.meter ((rate_F (L := s.L)).trans s.total_one)

theorem tower_clash (a b m c : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (h1 : (2 ^ (2 ^ (m ^ b))) ^ 2 ≤ c)
    (h2 : (c : ℝ) ≤ ((2 ^ (2 ^ (m ^ a)) : ℕ) : ℝ)) : False := by
  have h2' : c ≤ 2 ^ (2 ^ (m ^ a)) := by exact_mod_cast h2
  have hm : m ^ a ≤ m ^ b := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [zero_pow ha.ne', zero_pow (ha.trans_le hab).ne']
    · exact Nat.pow_le_pow_right hm hab
  have hx : 2 ^ (2 ^ (m ^ a)) ≤ 2 ^ (2 ^ (m ^ b)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)
  have h2x : 2 ^ 1 ≤ 2 ^ (2 ^ (m ^ b)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)
  generalize 2 ^ (2 ^ (m ^ b)) = x at h1 hx h2x
  generalize 2 ^ (2 ^ (m ^ a)) = y at h2' hx
  nlinarith

theorem qn_clash (a b : ℕ) (hab : a ≤ b) (c : HNat)
    (h1 : hyRel2 (· ≤ ·) (hyLift1 (fun m : ℕ => m ^ 2) (QN b)) c)
    (h2 : hyVal (hnatToReal c) ≤ hyVal (Cloud a)) : False := by
  rw [hyRel2_iff] at h1
  simp only [hnatToReal, Cloud, Q, QN, Qbits, hyVal_lift1] at h1 h2
  generalize hyVal c = c at h1 h2
  generalize hyVal idx = i at h1 h2
  induction c using Germ.inductionOn with
  | _ c =>
    induction i using Germ.inductionOn with
    | _ i =>
      have e1 := Germ.liftRel_coe.mp h1
      have e2 := Germ.coe_le.mp h2
      obtain ⟨w, x, y⟩ := (e1.and e2).exists
      exact tower_clash (a + 1) (b + 1) (i w) (c w) (Nat.succ_pos a)
        (Nat.succ_le_succ hab) x y

theorem invites_false (D : Script) (inv : Init.Invites D) (room : Room D.S D.n) : False := by
  have h1 := room.large 2
  rw [inv.precision] at h1
  exact qn_clash 650000000 1000000000 (by norm_num) (hcard D.S) h1 inv.spectators

end BridgeObstruction.NsaSide

open Conjectures.Bsd.NsaShaMega in
theorem Conjectures.Bsd.PatchShaNsaPrereqsAndTransport : (
Conjectures.Bsd.PatchShaFaithful.NsaPrereqsAndTransportBridge) := by
  intro tape flag price cross activation packing edge tensor
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨1, le_rfl, fun D inv room => ?_⟩⟩
    exact (BridgeObstruction.NsaSide.invites_false D inv room).elim
  · constructor
    intro E
    refine Filter.Eventually.of_forall fun u a => ?_
    let ac : Account a :=
      { bill := fun _ _ => 0
        isFee := fun _ => by
          constructor
          · intros
            exact le_rfl
          · intros
            exact le_rfl
          · intros
            exact (add_zero (0 : ℝ)).symm.le
          · intros
            exact (mul_zero _).symm
        congr := by intros; rfl
        opening := by intros; exact zero_le_one }
    refine ⟨ac, ?_⟩
    intro S _
    letI := a.nf
    letI := a.gal
    exact (BridgeObstruction.NsaSide.site_false (S.site a.arena.unram targetMenu)).elim
  · constructor
    intro V B _ w I s _ bill _ hinit
    obtain ⟨i, _⟩ := hinit
    exact (BridgeObstruction.NsaSide.site_false (s i)).elim
  · constructor
    · intro V B _ w s
      exact (BridgeObstruction.NsaSide.site_false s).elim
    · intro V B _ w s
      exact (BridgeObstruction.NsaSide.site_false s).elim
  · constructor
    intro _ E
    exact (BridgeObstruction.SeedSide.no_geo E).elim
