import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.BaseChange
import Conjectures.Bsd.ClosureP03TowerExistence.Jets
import Conjectures.Bsd.ClosureP03TowerExistence.Widths

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from EC/Ell/PositiveProof.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open AG Function

variable (E : Curve) (A : Type) [CommRing A]

private theorem surj_origin {n : ℕ} (hn : n ≠ 1) :
    Surjective ((n • E.theta A).Γpull (E.origin A)) := by
  intro s
  have hc : (E.X A).toPt.comap s.val ∈ (0 : Line (E.X A)).sects := by
    have h := Line.comap_mem _ (E.X A).toPt s.property
    simpa only [Line.pull_nsmul, theta_origin, smul_zero, Line.pull_zero] using h
  have hp := Line.mul_mem (E.mono_mem A (.top hn)) hc
  rw [add_zero] at hp
  refine ⟨⟨_, hp⟩, Subtype.ext ?_⟩
  funext R x
  change E.mono A (.top hn) (R := R) 0 * s.val x = s.val x
  simp [mono_origin]

private theorem surj_origin_H {n : ℕ} (hn : n ≠ 1) (i : ℕ) :
    Surjective ((n • E.theta A).Hpull (E.origin A) i) := by
  cases i with
  | zero =>
    intro y
    obtain ⟨s, rfl⟩ := (Line.toH0_bijective _).2 y
    obtain ⟨x, rfl⟩ := E.surj_origin A hn s
    exact ⟨_, Line.Hpull_toH0 ..⟩
  | succ i =>
    intro y
    have := ((n • E.theta A).pull (E.origin A)).acyclic_of_affine (.pt A)
      (i + 1) (Nat.succ_ne_zero _)
    exact ⟨0, this.elim ..⟩

private theorem pow_injective {n : ℕ} (hn : 0 < n)
    (i k : ℕ) (L : Line (E.X A)) (hk : L = k • E.theta A + n • E.theta A)
    (hs : E.sz A ^ k ∈ (L - n • E.theta A).sects)
    (x : (n • E.theta A).H (i+1)) (hx : Line.Hmap hs (i+1) x = 0) :
    x = 0 := by
  induction k generalizing L with
  | zero =>
    rw [zero_smul, zero_add] at hk
    subst L
    rw [← Line.Hmap_one x, Line.Hmap_congr _ hs (pow_zero _).symm]
    exact hx
  | succ k ih =>
    rw [← add_smul] at hk
    subst L
    have hk0 := (n • E.theta A).mem_add_sub (Line.pow_mem (E.sz_mem A) k)
    have hk1 : E.sz A ∈ ((k+1+n) • E.theta A - (k • E.theta A + n • E.theta A)).sects := by
      rw [add_smul, succ_nsmul', add_assoc, add_sub_cancel_right]
      exact E.sz_mem A
    have hzero : Line.Hmap hk1 (i+1) (Line.Hmap hk0 (i+1) x) = 0 := by
      rw [← Line.Hmap_mul, Line.Hmap_congr _ hs (pow_succ' _ _).symm]
      exact hx
    have les := Line.les hk1 (E.divisor_origin A)
    obtain ⟨y,hy⟩ := (les.exact_a i _).mp hzero
    exact ih _ rfl hk0 (hy.symm.trans ((les.exact_c i _).mpr (E.surj_origin_H A (by omega) i y)))

private theorem acyclic {n : ℕ} (hn : 0 < n) : (n • E.theta A).Acyclic := by
  intro i hi
  obtain _|i := i
  · exact (hi rfl).elim
  have hz (x : (n • E.theta A).H (i+1)) : x = 0 := by
    have ss := ((n • E.theta A).pull (E.finiteSub A).ι).acyclic_of_affine
      (E.finiteSub_isAffine A) _ hi
    obtain ⟨k,hk⟩ := (n • E.theta A).kill_pow (E.sz_mem A) x (ss.elim ..)
    exact E.pow_injective A hn i k _ rfl _ x hk
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

private theorem bc_of_basis {A B : Type} [CommRing A] [CommRing B]
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    {φ : A →+* B} {f : M →ₛₗ[φ] N} {ι : Type*}
    (v : Module.Basis ι A M) (w : Module.Basis ι B N) (h : ∀ i, f (v i) = w i) :
    IsBC f := by
  constructor
  intro alg eq
  subst φ
  let e := (v.baseChange B).equiv w (.refl _)
  have he : e.toLinearMap.comp (IsBC.tensor A B M) = f := by
    apply v.ext
    intro i
    rw [h, LinearMap.comp_apply, IsBC.tensor_apply, ← Module.Basis.baseChange_apply]
    exact Module.Basis.equiv_apply ..
  exact ⟨e, DFunLike.congr_fun he⟩

private theorem good {n : ℕ} (hn : 0 < n) : (n • E.theta A).GoodBaseChange := by
  have free := Module.Free.of_basis ((E.monoBasis A n).map (Line.sectsEquiv _))
  apply Bundle.goodBaseChange_of_acyclic
  · intro B _ φ
    change ((n • E.theta A).base φ).Acyclic
    rw [Line.base_nsmul]
    exact E.acyclic B hn
  · exact Module.Finite.of_basis ((E.monoBasis A n).map (Line.sectsEquiv _))
  · infer_instance
  · intro B _ φ
    have hw : ∃ w : Module.Basis (Pole n) B ((n • E.theta A).base φ).bundle.sects,
        ∀ i a b, (w i).val a b = E.mono B i := by
      rw [Line.base_nsmul]
      change ∃ w : Module.Basis (Pole n) B (n • E.theta B).bundle.sects,
        ∀ i a b, (w i).val a b = E.mono B i
      refine ⟨(E.monoBasis B n).map (Line.sectsEquiv _), fun i a b => ?_⟩
      rw [Module.Basis.map_apply]
      exact E.monoBasis_val B i
    obtain ⟨w,hw⟩ := hw
    refine bc_of_basis ((E.monoBasis A n).map (Line.sectsEquiv _)) w ?_
    intro i
    rw [Module.Basis.map_apply]
    apply Subtype.ext
    ext a b : 1
    change (E.X A).extend φ (E.monoBasis A n i).val = (w i).val a b
    rw [monoBasis_val, hw]
    exact E.extend_mono φ i

theorem thetaPositive : ThetaPositive where
  positive E A _ _ hn := ⟨E.acyclic A hn, E.good A hn⟩

end Conjectures.Bsd.SeedEcTower.Curve

end

end


/- Adapted from EC/Unary/Points.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open AG AG.Space

variable {E : Curve} {F : Type} [Field F] [E.Smooth F] {ι : Type*}

namespace AG.Line.HasDiv

lemma thetaAt (a : E.Point F) : (E.thetaAt a.toProj).HasDiv 1 a :=
  translate_theta_neg a

lemma sum_thetaAt [CubeLaw] (S : Finset ι) (x : ι → E.Point F) :
    (∑ i ∈ S, E.thetaAt (x i).toProj).HasDiv S.card (∑ i ∈ S, x i) := by
  simpa using sum (S := S) (fun i _ => thetaAt (x i))

end AG.Line.HasDiv

namespace Curve

lemma zAt_eq_zero_point (x y : E.Point F) :
    E.zAt x.toProj (R := .of F F) y.toProj = 0 ↔ y = x := by
  rw [zAt_eq_zero]
  change y.toProj = x.toProj.map (RingHom.id F) ↔ _
  rw [Proj.map_id]
  exact (E.project F).injective.eq_iff

lemma prod_zAt_eq_zero_point (S : Finset ι) (x : ι → E.Point F) (y : E.Point F) :
    (∏ i ∈ S, E.zAt (x i).toProj) (R := .of F F) y.toProj = 0 ↔ ∃ i ∈ S, y = x i := by
  change Fn.eval (X := E.X F) (R := .of F F) y.toProj
    (∏ i ∈ S, E.zAt (x i).toProj) = _ ↔ _
  rw [map_prod, Finset.prod_eq_zero_iff]
  exact exists_congr fun _ => and_congr_right fun _ => zAt_eq_zero_point _ _

end Curve

lemma AG.Line.HasDiv.exists_section_points [CubeLaw]
    {L : Line (E.X F)} (S : Finset ι) (x : ι → E.Point F)
    (h : L.HasDiv S.card (∑ i ∈ S, x i)) :
    ∃ s ∈ L.sects, ∀ y : E.Point F,
        s (R := .of F F) y.toProj = 0 ↔ ∃ i ∈ S, y = x i := by
  obtain ⟨u, hu, hu'⟩ := Line.pic_eq.mp ((sum_thetaAt S x).pic_eq h)
  refine ⟨_, Line.mul_mem_sub hu (Line.prod_mem S _ (fun i _ => E.zAt_mem (x i).toProj)), ?_⟩
  intro y
  rw [Fn.mul_apply]
  have unit : IsUnit (u (R := .of F F) y.toProj) :=
    hu'.map (Fn.eval (X := E.X F) (R := .of F F) y.toProj)
  rw [unit.mul_right_eq_zero, Curve.prod_zAt_eq_zero_point]

end Conjectures.Bsd.SeedEcTower

end

end

end


/- Adapted from EC/Unary/Factor.lean -/

section

section

namespace Conjectures.Bsd.SeedEcTower

open AG CategoryTheory

class UnaryFactor : Prop where
  factor {E : Curve} {F : Type} [Field F] [IsAlgClosed F] [E.Smooth F]
    {n : ℤ} (hn : (n : F) ≠ 0) (a : E.Point F)
    {ι : Type} [Fintype ι] (x : ι → E.Point F) (hi : Function.Injective x)
    (hx : ∀ y, y ∈ Set.range x ↔ n • y = a) :
    ∃ u ∈ ((E.thetaAt a.toProj).pull (n • 𝟙 _) - ∑ i, E.thetaAt (x i).toProj).sects,
      IsUnit u ∧
      (n • 𝟙 (E.X F)).comap (E.zAt a.toProj) = u * ∏ i, E.zAt (x i).toProj

end Conjectures.Bsd.SeedEcTower

end

end


/- Adapted from EC/Unary/ProofRR.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open AG AG.Space Function Module

variable {F : Type} [Field F]

private structure Step (u v : ℕ → ℕ) (r : ℕ) : Prop where
  bound : r ≤ 1
  more : v 0 = u 0 + r
  less : u 1 + r = v 1 + 1
  high (n) : u (n+2) = v (n+2)

private lemma exact_rank {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module F A] [Module F B] [Module F C]
    [Module.Finite F B] {f : A →ₗ[F] B} {g : B →ₗ[F] C} (h : Exact f g) :
    finrank F B = finrank F f.range + finrank F g.range := by
  rw [← h.linearMap_ker_eq, add_comm, g.finrank_range_add_finrank_ker]

private lemma stepLES {A B C : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)] [∀ n, AddCommGroup (C n)]
    [∀ n, Module F (A n)] [∀ n, Module F (B n)] [∀ n, Module F (C n)]
    [∀ n, Module.Finite F (A n)] [∀ n, Module.Finite F (B n)] [∀ n, Module.Finite F (C n)]
    {i : ∀ n, A n →ₗ[F] B n} {p : ∀ n, B n →ₗ[F] C n} {δ : ∀ n, C n →ₗ[F] A (n+1)}
    (h : LES i p δ) (h0 : finrank F (C 0) = 1) (hs : ∀ n, finrank F (C (n+1)) = 0) :
    Step (fun n => finrank F (A n)) (fun n => finrank F (B n)) (finrank F (p 0).range) := by
  have c n := exact_rank (h.exact_c n)
  have t n : finrank F (p (n+1)).range = 0 ∧ finrank F (δ (n+1)).range = 0 :=
    Nat.add_eq_zero_iff.mp ((c _).symm.trans (hs n))
  constructor
  · rw [← h0, c]
    exact Nat.le_add_right ..
  · rw [exact_rank (h.exact_b 0), LinearMap.finrank_range_of_inj h.inj_zero]
  · rw [exact_rank (h.exact_a 0),exact_rank (h.exact_b (0+1)),(t 0).1]
    have := c 0
    omega
  · intro n
    rw [exact_rank (h.exact_a (n+1)),exact_rank (h.exact_b (n+2)),(t (n+1)).1,(t n).2,
      zero_add, add_zero]

private def pointH (L : Line (pt F)) : L.H 0 ≃ₗ[F] F :=
  let f : L.sects →ₗ[F] F := (Fn.eval (X := pt F) (R := .self F) ()).toLinearMap.comp
    (L.sects.restrictScalars F).subtype
  L.equivH0.symm.trans (.ofBijective f (L.eval_bijective (.pt _)))

private lemma point_finite (L : Line (pt F)) : ∀ q, Module.Finite F (L.H q)
  | 0 => Module.Finite.equiv (pointH L).symm
  | q+1 => by have := L.acyclic_of_affine (.pt _) (q+1) q.succ_ne_zero; infer_instance

variable {E : Curve} [E.Smooth F]

private def RRline (a : E.Point F) (d : ℤ) : Line (E.X F) :=
  (d - 1) • E.theta F + E.thetaAt a.toProj

private def β (a : E.Point F) (d : ℤ) (q : ℕ) : ℕ :=
  finrank F ((RRline a d).H q)

private def rank (L : Line (E.X F)) : ℕ :=
  finrank F (L.Hpull (E.origin F) 0).range

omit [E.Smooth F] in

private lemma rank_pos [Curve.ThetaPositive] (L : Line (E.X F)) {s : (E.X F).Fn} (hs : s ∈ L.sects)
    (hne : s (R := .self F) (0 : E.Proj F) ≠ 0) :
    0 < rank L := by
  let f := L.Hpull (E.origin F) 0
  have := point_finite (L.pull (E.origin F)) 0
  unfold rank
  by_contra! hz
  have ht : f.range = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
  have he : L.Hpull (E.origin F) 0 (L.toH0 ⟨s,hs⟩) = 0 := by
    have : f (L.toH0 ⟨s,hs⟩) ∈ f.range := ⟨_,rfl⟩
    rw [ht] at this
    exact this
  rw [Line.Hpull_toH0, ← map_zero (L.pull (E.origin F)).toH0] at he
  exact hne (congrArg (fun z => z.val (R := .self F) ())
    ((L.pull (E.origin F)).toH0_bijective.1 he))

private lemma RRline_one (a : E.Point F) : RRline a 1 = E.thetaAt a.toProj := by
  simp [RRline]

private lemma RRline_zero : RRline (0 : E.Point F) 0 = 0 := by
  simp [RRline]

omit [E.Smooth F] in

private lemma theta_rank [Curve.ThetaPositive] (n : ℕ) : finrank F ((n • E.theta F).H 0) = max n 1 := by
  rw [← (n • E.theta F).equivH0.finrank_eq, finrank_eq_card_basis (E.monoBasis F n)]
  simp

section

variable [Curve.ThetaPositive] (a : E.Point F)

private lemma beta_one (q : ℕ) : β a 1 q = if q = 0 then 1 else 0 := by
  let e := translateIso (-(E.points F a))
  rw [β, RRline_one]
  change finrank F (((E.theta F).pull e.hom).H q) = _
  rw [← ((E.theta F).HpullEquiv e q).finrank_eq]
  split_ifs with h
  · subst q
    have t := theta_rank (E := E) (F := F) 1
    rw [one_smul] at t
    exact t
  · have := E.theta_acyclic F q h
    exact finrank_zero_of_subsingleton

private lemma step (d : ℤ) : Step (β a d) (β a (d+1)) (rank (RRline a (d+1))) := by
  have fin (L : Line (E.X F)) (q) : Module.Finite F (L.H q) := Bundle.finite_H_field L.bundle _
  have hm : E.sz F ∈ (RRline a (d+1) - RRline a d).sects := by
    have : RRline a (d+1) - RRline a d = E.theta F := by
      simp only [RRline, add_sub_cancel_right, sub_smul, one_smul]
      abel
    rw [this]
    exact E.sz_mem F
  let N := (RRline a (d+1)).pull (E.origin F)
  have := point_finite N
  exact stepLES (Line.les hm (E.divisor_origin F))
    ((pointH N).finrank_eq.trans (finrank_self _))
    (fun q => by
      have := N.acyclic_of_affine (.pt _) (q+1) q.succ_ne_zero
      exact finrank_zero_of_subsingleton)

private lemma prev (d : ℤ) : Step (β a (d-1)) (β a d) (rank (RRline a d)) := by
  simpa using step a (d-1)

private lemma euler (d : ℤ) : (β a d 0 : ℤ) - β a d 1 = d := by
  induction d using Int.inductionOn' with
  | b => exact 1
  | zero => simp [beta_one]
  | succ k _ _ => obtain ⟨_,_,_,_⟩ := step a k; omega
  | pred k _ _ => obtain ⟨_,_,_,_⟩ := prev a k; omega

private lemma high (d : ℤ) (q : ℕ) : β a d (q+2) = 0 := by
  induction d using Int.inductionOn' with
  | b => exact 1
  | zero => simp [beta_one]
  | succ k _ ih => rwa [← (step a k).high]
  | pred k _ ih => rwa [(prev a k).high]

open Classical in

private lemma beta_zero : β a 0 0 = if a = 0 then 1 else 0 := by
  split_ifs with ha
  · subst a
    rw [β, RRline_zero]
    have t := theta_rank (E := E) (F := F) 0
    rw [zero_smul] at t
    exact t
  · have he := (prev a 1).more
    rw [beta_one, RRline_one, sub_self, ite_eq_left rfl] at he
    have hn := rank_pos _ (E.zAt_mem a.toProj)
      (fun h => ha ((E.zAt_eq_zero_point a 0).mp h).symm)
    omega

private lemma beta_neg_one : β a (-1) 0 = 0 := by
  have he := (prev a 0).more
  rw [beta_zero, zero_sub] at he
  split_ifs at he with ha
  · subst a
    rw [RRline_zero] at he
    have hn : 0 < rank (0 : Line (E.X F)) := rank_pos _ Line.one_mem one_ne_zero
    omega
  · omega

private lemma beta_pos (d : ℤ) (hd : 0 < d) : β a d 1 = 0 := by
  induction d using Int.inductionOn' with
  | b => exact 1
  | zero => simp [beta_one]
  | pred => omega
  | succ k hk ih =>
    obtain ⟨_,_,_,_⟩ := step a k
    omega

private lemma beta_neg (d : ℤ) (hd : d < 0) : β a d 0 = 0 := by
  induction d using Int.inductionOn' with
  | b => exact -1
  | zero => exact beta_neg_one a
  | succ => omega
  | pred k hk ih =>
    have := (prev a k).more
    omega

open Line.HasDiv in

private lemma beta_table (d : ℤ) (q : ℕ) : β a d q = hq d a q := by
  have he := euler a d
  match q with
  | 0 | 1 =>
    rw [hq, h0]
    rcases lt_trichotomy d 0 with hd|rfl|hd
    · have := beta_neg a d hd
      split_ifs <;> omega
    · rw [beta_zero] at he
      have := beta_zero a
      by_cases ha : a = 0 <;> simp only [neg_zero, true_and, ha, ↓reduceIte] at * <;> omega
    · have := beta_pos a d hd
      split_ifs <;> omega
  | q+2 => exact high a d q

end

theorem unaryRR [Curve.ThetaPositive] : UnaryRR where
  table {E F} _ _ {L d a} h q := by
    have h' : (RRline a d).HasDiv d a := by
      rw [Line.HasDiv, RRline, map_add, map_zsmul]
      rfl
    obtain ⟨e⟩ := Line.nonempty_H_equiv (h.pic_eq h') q
    exact ⟨Bundle.finite_H_field L.bundle _, e.finrank_eq.trans (beta_table ..)⟩

open Line.HasDiv

private lemma unique_zero [UnaryRR] {d : ℤ} {a : E.Point F}
    (h : (0 : Line (E.X F)).HasDiv d a) : d = 0 ∧ a = 0 := by
  have eq q := (h.finrank_H q).symm.trans (zero.finrank_H q)
  by_contra hn
  have i := eq 0
  have j := eq 1
  simp [hq,h0,hn] at i j
  omega

theorem unary [Curve.ThetaPositive] [CubeLaw] [UnaryRR] : Unary where
  sections {_ _} _ _ {L _ _} h :=
    have := h.finite_H 0
    ⟨Module.Finite.equiv L.equivH0.symm, L.equivH0.finrank_eq.trans (h.finrank_H 0)⟩
  unique h h' := by
    have hh := h.sub h'
    rw [sub_self] at hh
    obtain ⟨i,j⟩ := unique_zero hh
    exact ⟨sub_eq_zero.mp i,sub_eq_zero.mp j⟩

end Conjectures.Bsd.SeedEcTower

end

end


/- Adapted from EC/Unary/ProofDeck.lean -/

section

section

namespace Conjectures.Bsd.SeedEcTower

open CategoryTheory AG AG.Space UnaryAux

class UnaryShifts : Prop where
  pi {ι : Type} [Fintype ι] (E : ι → Curve) {F : Type} [Field F] [IsAlgClosed F]
    [∀ i, (E i).Smooth F] {n : ℤ} (hn : (n:F) ≠ 0) :
    Shifts (n • 𝟙 _) (box (fun i => (E i).theta F))

section

variable [UnaryShifts] [UnaryCover] [UnaryStable] [Unary] [CubeLaw]

theorem unaryCoh : UnaryCoh where
  injective {ι m} _ _ _ E {F} _ _ _ {n} hn V q := by
    let := Fintype.ofFinite ι
    exact (UnaryShifts.pi E hn).injective (detect_pi F E) hn (fibers_pi E F hn)
      (fun _ => theta_descends E F (fun i => detect_curve _ _) (detect_pi F E) hn) V q

private lemma descends_pi {ι : Type} [Finite ι] (E : ι → Curve)
    (F : Type) [Field F] [IsAlgClosed F] [∀ i, (E i).Smooth F]
    {n : ℤ} (hn : (n:F) ≠ 0) (L : Line (pi fun i => (E i).X F)) :
    Descends n L := by
  let := Fintype.ofFinite ι
  intro s
  exact BDescends.line ((UnaryShifts.pi E hn).descends (detect_pi F E) hn (fibers_pi E F hn)
    (fun _ => theta_descends E F (fun _ => detect_curve _ _) (detect_pi F E) hn) L.bundle)

theorem unaryDeck : UnaryDeck where
  pi E F _ _ _ := deckFacts (detect_pi F E) (fibers_pi E F) (descends_pi E F)
  curve E F _ _ _ :=
    deckFacts (detect_curve E F) (fibers_curve E F) (fun hn =>
      Descends.of_retract (descends_pi (fun _ : Unit => E) F hn)
        (Hom.pi fun _ => 𝟙 _) (proj _ ()) rfl rfl rfl)

end

end Conjectures.Bsd.SeedEcTower

end

end


/- Adapted from EC/Unary/ProofShifts.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open AG CategoryTheory UnaryAux Filter

variable {F : Type} [Field F] {X : Space F}

private theorem shifts {u : X ⟶ X} {T : Line X} (h : T.Polar) (hu : (T.pull u).Polar) :
    Shifts u T := by
  have := h.projective
  refine ⟨inferInstance, ?_⟩
  intro m _ _ V
  obtain ⟨a,ha⟩ := h.positive
  obtain ⟨b,hb⟩ := hu.positive
  obtain ⟨d,hd,k,f,hf,e⟩ :=
    ((eventually_ge_atTop (a+b+1)).and (h.ample.eventually_mono V)).exists
  obtain ⟨j,W,g,hg,s⟩ := Bundle.exists_coker hf e
  have les := Bundle.les hf hg s
  exact ⟨d,by omega,Fin k,inferInstance,inferInstance,Fin j,inferInstance,inferInstance,W,⟨{
    f := f
    g := g
    hf := hf
    hg := hg
    comp := s.zero
    exactΓ := Bundle.Γmap_exact hf hg s
    inj' := Bundle.Γmap_injective _ (s.map _).mono
    acyclic' := by
      rw [Bundle.pull_twist, Line.pull_nsmul]
      exact (hb d (by omega)).1.copies
    delta := Bundle.delta hf hg
    delta' := Bundle.delta (Bundle.comap_mem u hf) (Bundle.comap_mem u hg)
    exact := les.exact_c
    exact' := (Bundle.les _ _ (s.map _)).exact_c
    surj q := Ex.surj (les.exact_a q) ((ha d (by omega)).1.copies (q+1) q.succ_ne_zero)
    pull _ x := (Bundle.Hpull_delta hf hg s u x).symm
  }⟩⟩

theorem unaryShifts [Curve.ThetaPositive] [CubeLaw] [Cohigher] :
    UnaryShifts where
  pi {_} _ E {F} _ _ _ {n} hn := by
    have hn' : n ≠ 0 := by rintro rfl; simp at hn
    apply shifts
    · exact Cohigher.polarized_pi _ (fun i => (E i).theta_polar F)
    rw [pull_box _ (fun i => n • 𝟙 ((E i).X F)) _ (fun _ => rfl)]
    apply Cohigher.polarized_pi
    intro i
    have hn2 := sq_pos_of_ne_zero hn'
    apply (((E i).theta_polar F).nsmul (show 0 < (n^2).toNat by omega)).of_pic
    apply (Line.HasDiv.nsmul_theta _).pic_eq
    rw [Int.toNat_of_nonneg (sq_nonneg _)]
    simpa using (Line.HasDiv.theta (E := E i) (F := F)).pull_int n

end Conjectures.Bsd.SeedEcTower

end

end


/- Adapted from EC/Unary/ProofCover.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open AG CategoryTheory Function

class UnaryDivide : Prop where
  divide {E : Curve} {F : Type} [Field F] [E.Smooth F]
    {L : Line (E.X F)} {s : (E.X F).Fn} (hs : s ∈ L.sects)
    {ι : Type} [Fintype ι] (x : ι → E.Point F) (hi : Injective x)
    (hx : ∀ i, s (R := .self F) (x i).toProj = 0) :
    ∃ u ∈ (L - ∑ i, E.thetaAt (x i).toProj).sects, s = (∏ i, E.zAt (x i).toProj) * u

variable {E : Curve} {F : Type} [Field F] [E.Smooth F] {n : ℤ}

private def pullZ (n : ℤ) (a : E.Point F) : (E.X F).Fn :=
  (n • 𝟙 (E.X F)).comap (E.zAt a.toProj)

private lemma pullZ_mem (a : E.Point F) :
    pullZ n a ∈ ((E.thetaAt a.toProj).pull (n • 𝟙 _)).sects :=
  Line.comap_mem _ _ (E.zAt_mem _)

private lemma pullZ_zero (a y : E.Point F) :
    pullZ n a (R := .self F) y.toProj = 0 ↔ n • y = a := by
  rw [← Curve.zAt_eq_zero_point]
  have e : (n • y).toProj = n • y.toProj := map_zsmul (E.project F) _ _
  rw [e]
  rfl

private lemma pullZ_jet {a y : E.Point F} (hy : n • y = a) :
    E.jet y.toProj 1 (pullZ n a) = n := by
  rw [Curve.jet_def, Curve.taylor_apply, pullZ, Space.Hom.comap_apply,
    Curve.zAt_apply, Space.Hom.zsmul_apply, Space.id_apply, Curve.arcAt]
  have e : n • y.toProj = a.toProj := by rw [← hy]; exact (map_zsmul (E.project F) _ _).symm
  rw [smul_add, ← Curve.Proj.map_zsmul, e,
    show algebraMap F (LR.of F (PowerSeries F)) = PowerSeries.C from rfl, add_sub_cancel_right,
    Curve.coeff_one_arc_zsmul]

variable [IsAlgClosed F]

private lemma unit_of {L : Line (E.X F)} {s : (E.X F).Fn} (hs : s ∈ L.sects)
    (h : ∀ x : E.Point F, s (R := .self F) x.toProj ≠ 0) : IsUnit s := by
  apply (Line.unit_iff_point hs).mpr
  intro x
  obtain ⟨p,rfl⟩ := (E.project F).surjective x
  exact h p

private lemma pullZ_factor [UnaryDivide] (hn : (n:F) ≠ 0) (a : E.Point F)
    {ι : Type} [Fintype ι] (x : ι → E.Point F) (hi : Injective x)
    (hx : ∀ y, y ∈ Set.range x ↔ n • y = a) :
    ∃ u ∈ ((E.thetaAt a.toProj).pull (n • 𝟙 _) - ∑ i, E.thetaAt (x i).toProj).sects,
      IsUnit u ∧ pullZ n a = u * ∏ i, E.zAt (x i).toProj := by
  obtain ⟨u,hu,e⟩ := UnaryDivide.divide (pullZ_mem (n := n) a) x hi
    (fun i => (pullZ_zero ..).mpr ((hx _).mp ⟨i,rfl⟩))
  refine ⟨u,hu,unit_of hu ?_, e.trans (mul_comm ..)⟩
  intro y hz
  have hy : n • y = a := by
    rw [← pullZ_zero, e, Space.Fn.mul_apply, hz, mul_zero]
  have v : E.Van y.toProj 1 (∏ i, E.zAt (x i).toProj) := by
    rw [Curve.van_one_iff_eval _ (Line.prod_mem _ _ (fun i _ => E.zAt_mem (x i).toProj)),
      Curve.prod_zAt_eq_zero_point]
    obtain ⟨i,hi⟩ := (hx y).mpr hy
    exact ⟨i,Finset.mem_univ _,hi.symm⟩
  apply hn
  rw [← pullZ_jet hy, e, v.jet_mul_right,
    (Curve.associated_jet_zero y.toProj hu).eq_zero_iff.mpr hz, mul_zero]

private lemma point_infinite (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F] :
    Infinite (E.Point F) := by
  apply Infinite.of_surjective (fun p => p.x)
  intro x
  obtain ⟨y,hy⟩ : ∃ y, E.On x y := IsAlgClosed.exists_pow_nat_eq _ (by decide)
  exact ⟨E.affine x y hy,rfl⟩

variable [CubeLaw] [Unary]

private lemma point_surj (hn : n ≠ 0) : Surjective ((n • ·) : E.Point F → E.Point F) := by
  intro a
  by_contra! h
  have e := ((Line.HasDiv.thetaAt a).pull_int n).pic_eq_zero_iff.mp
    (Line.pic_eq_zero.mpr ⟨_,pullZ_mem a,unit_of (pullZ_mem a) (fun x hx => h x ((pullZ_zero ..).mp hx))⟩)
  exact (pow_ne_zero 2 hn) (by simpa using e.1)

private lemma coverPointFinite [UnaryDivide] (hn : n ≠ 0) (a : E.Point F) :
    Finite {x : E.Point F // n • x = a} := by
  by_contra h
  have := not_finite_iff_infinite.mp h
  let m := (n^2).toNat + 1
  let emb : Fin m ↪ {x : E.Point F // n • x = a} :=
    (Fin.valEmbedding).trans (Infinite.natEmbedding _)
  let x : Fin m → E.Point F := Subtype.val ∘ emb
  obtain ⟨u,hu,e⟩ := UnaryDivide.divide (pullZ_mem (n := n) a) x
    (Subtype.val_injective.comp emb.injective)
    (fun i => (pullZ_zero ..).mpr (emb i).property)
  have hs := (((Line.HasDiv.thetaAt a).pull_int n).sub
    (Line.HasDiv.sum_thetaAt Finset.univ x)).subsingleton_neg (by
      rw [one_mul, Finset.card_univ, Fintype.card_fin]; omega)
  have uz : u = 0 := congrArg Subtype.val (hs.allEq ⟨u,hu⟩ 0)
  have := point_infinite E F
  obtain ⟨b,hb⟩ := exists_ne a
  obtain ⟨y,rfl⟩ := point_surj hn b
  apply hb
  rw [← pullZ_zero, e, uz, mul_zero]
  rfl

private lemma point_card [UnaryDivide] [UnaryFactor] (hn : (n:F) ≠ 0) (a : E.Point F) :
    (Nat.card {x : E.Point F // n • x = a} : ℤ) = n^2 := by
  have := coverPointFinite (n := n) (by rintro rfl; simp at hn) a
  let := Fintype.ofFinite {x : E.Point F // n • x = a}
  let x : {x : E.Point F // n • x = a} → E.Point F := Subtype.val
  obtain ⟨u,hu,v,-⟩ := UnaryFactor.factor hn a x Subtype.val_injective
    (by simp [x])
  have e := ((Line.HasDiv.sum_thetaAt Finset.univ x).pic_eq_iff
    ((Line.HasDiv.thetaAt a).pull_int n)).mp (Line.pic_eq.mpr ⟨_,hu,v⟩)
  simpa [Nat.card_eq_fintype_card] using e.1

end Conjectures.Bsd.SeedEcTower

namespace Conjectures.Bsd.SeedEcTower

theorem unaryFactor [UnaryDivide] : UnaryFactor where
  factor := pullZ_factor

theorem unaryCover [UnaryDivide] [CubeLaw] [Unary] [UnaryFactor] :
    UnaryCover where
  surjective _ _ _ _ _ := point_surj
  finite _ _ _ _ _ := coverPointFinite
  card _ _ _ _ _ := point_card
  infinite := point_infinite

end Conjectures.Bsd.SeedEcTower

end

end


/- Adapted from EC/Jet/Rank.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG.Line

open Space Curve IsLocalRing Function Module

variable {E : Curve} {ι : Type*}

section Local

variable {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A]

def jetSeq (L : Line (E.X A)) (P : E.Proj A) (r : ℕ) :
    L.sects →ₗ[A] (Fin r → A) :=
  (E.jetSeq P r).comp (L.sects.restrictScalars A).subtype

def jetSeqs (L : Line (E.X A)) (P : ι → E.Proj A) (r : ι → ℕ) :
    L.sects →ₗ[A] ((i : ι) → Fin (r i) → A) := LinearMap.pi fun i => L.jetSeq (P i) (r i)

variable (L : Line (E.X A))

@[simp] theorem jetSeq_apply (P : E.Proj A) (r : ℕ) (s : L.sects) (j : Fin r) :
    L.jetSeq P r s j = E.jet P j s.val := rfl

theorem jetSeq_eq_zero (P : E.Proj A) (r : ℕ) (s : L.sects) :
    L.jetSeq P r s = 0 ↔ E.Van P r s.val := van_iff_seq.symm

variable (P : ι → E.Proj A) (r : ι → ℕ)

@[simp] theorem jetSeqs_apply (s : L.sects) (i : ι) :
    L.jetSeqs P r s i = L.jetSeq (P i) (r i) s := rfl

theorem jetSeqs_eq_zero (s : L.sects) :
    L.jetSeqs P r s = 0 ↔ ∀ i, E.Van (P i) (r i) s.val := by
  rw [funext_iff]
  simp [jetSeq_eq_zero]

variable [JetDivision] [Fintype ι]

theorem ker_equiv_of_van (hinj : Injective fun i => (P i).map (residue A))
    {M : Type*} [AddCommGroup M] [Module A M] (f : L.sects →ₗ[A] M)
    (hf : ∀ s, f s = 0 ↔ ∀ i, E.Van (P i) (r i) s.val) :
    Nonempty ((L - ∑ i, r i • E.thetaAt (P i)).sects ≃ₗ[A] LinearMap.ker f) := by
  let z := ∏ i, E.zAt (P i)^r i
  have hz : z ∈ (∑ i, r i • E.thetaAt (P i)).sects :=
    prod_mem _ _ fun _ _ => pow_mem (E.zAt_mem _) _
  have hm : (E.X A).Monic z := Monic.prod _ fun _ _ => (monic_zAt _).pow _
  let g : (L - ∑ i, r i • E.thetaAt (P i)).sects →ₗ[A] L.sects :=
    { toFun := fun t => ⟨z*t.val, by simpa using mul_mem hz t.property⟩
      map_add' := fun t u => Subtype.ext (mul_add z t.val u.val)
      map_smul' := fun a t => Subtype.ext (mul_smul_comm a z t.val) }
  have hg (t) : g t ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, hf]
    intro i
    apply (van_iff_dvd (g t).property).mpr
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) t.val
  refine ⟨LinearEquiv.ofBijective (g.codRestrict _ hg) ⟨fun a b h => ?_, ?_⟩⟩
  · exact Subtype.ext (hm.cancel a.property b.property
      (congrArg Subtype.val (congrArg Subtype.val h)))
  · rintro ⟨s,hs⟩
    obtain ⟨t,ht,e⟩ := divide_many P hinj r Finset.univ s.property
      (fun i _ => (hf s).mp hs i)
    exact ⟨⟨t,ht⟩, Subtype.ext (Subtype.ext e.symm)⟩

end Local

namespace HasDiv

variable [CubeLaw] [Unary] [JetDivision]
  {F : Type} [Field F] [E.Smooth F] {L : Line (E.X F)} {d : ℤ} {a : E.Point F}
  [Fintype ι] (h : L.HasDiv d a) (P : ι → E.Point F) (hinj : Injective P) (r : ι → ℕ)

include h hinj

theorem finrank_ker_of_van {M : Type*} [AddCommGroup M] [Module F M] (f : L.sects →ₗ[F] M)
    (hf : ∀ s, f s = 0 ↔ ∀ i, E.Van (P i).toProj (r i) s.val) :
    finrank F (LinearMap.ker f) = h0 (d - ↑(∑ i, r i)) (a - ∑ i, r i • P i) := by
  obtain ⟨e⟩ := ker_equiv_of_van L (fun i => (P i).toProj) r
    ((Proj.map_injective (residue F).injective).comp (Point.toProj_injective.comp hinj)) f hf
  have hp (i) : (E.thetaAt (P i).toProj).HasDiv 1 (P i) := translate_theta_neg (P i)
  rw [← e.finrank_eq]
  exact (h.sub (by simpa using sum (S := Finset.univ) (fun i _ => (hp i).nsmul (r i)))).finrank_sects

omit h hinj in

structure Ranks (d : ℤ) (a : E.Point F) (len : ℕ) (sum : E.Point F)
    {S T : Type*} (f : S → T) : Prop where
  inj : d < len → Injective f
  surj : (len : ℤ) < d → Surjective f
  bij : d = len → sum ≠ a → Bijective f

private theorem ranks_linear {M : Type*} [AddCommGroup M] [Module F M] [FiniteDimensional F M]
    (f : L.sects →ₗ[F] M)
    (hf : ∀ s, f s = 0 ↔ ∀ i, E.Van (P i).toProj (r i) s.val)
    (hm : finrank F M = ∑ i, r i) :
    Ranks d a (∑ i, r i) (∑ i, r i • P i) f := by
  have := h.finite
  have eq := h.finrank_ker_of_van P hinj r f hf
  have rank := f.finrank_range_add_finrank_ker
  rw [h.finrank_sects] at rank
  constructor
  · intro hd
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero, eq, h0,
      ite_eq_right (fun h => hd.ne (sub_eq_zero.mp h.1))]
    omega
  · intro hd
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [eq, h0, h0, ite_eq_right, ite_eq_right] at rank
    · omega
    · rintro ⟨h,_⟩; omega
    · rintro ⟨h,_⟩; omega
  · intro hd hsum
    rw [hd, h0, sub_self, ite_eq_right (fun h => hsum (sub_eq_zero.mp h.2).symm)] at eq
    have eq0 : finrank F (LinearMap.ker f) = 0 := eq
    constructor
    · exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp eq0)
    · rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      refine le_antisymm (Submodule.finrank_le _) ?_
      rw [eq0, add_zero] at rank
      rw [rank, h0]
      split
      · rename_i h; have := h.1; omega
      · omega

theorem jetSeqs_ranks :
    Ranks d a (∑ i, r i) (∑ i, r i • P i) (L.jetSeqs (fun i => (P i).toProj) r) :=
  h.ranks_linear P hinj r _ (jetSeqs_eq_zero _ _ _) (by rw [finrank_pi_fintype]; simp)

omit hinj in

theorem jetSeq_ranks (p : E.Point F) (n : ℕ) :
    Ranks d a n (n • p) (L.jetSeq p.toProj n) := by
  simpa using h.ranks_linear (fun _ : Unit => p) (injective_of_subsingleton _)
    (fun _ => n) (L.jetSeq p.toProj n) (fun s => by simp [jetSeq_eq_zero]) (by simp)

theorem eval_ranks :
    Ranks d a (Fintype.card ι) (∑ i, P i)
      (fun s : L.sects => fun i => s.val (R := LR.self F) (P i).toProj) := by
  let f : L.sects →ₗ[F] (ι → F) := LinearMap.pi fun i =>
    (Fn.eval (X := E.X F) (R := LR.self F) (P i).toProj).toLinearMap.comp
      (L.sects.restrictScalars F).subtype
  have hf (s : L.sects) : f s = 0 ↔ ∀ i, E.Van (P i).toProj 1 s.val := by
    rw [funext_iff]
    exact forall_congr' fun i => (van_one_iff_eval (P i).toProj s.property).symm
  have H := h.ranks_linear P hinj (fun _ => 1) f hf (by simp)
  simp only [one_smul, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at H
  exact H

theorem eval_injective (hd : d < Fintype.card ι) :
    Injective (fun s : L.sects => fun i => s.val (R := LR.self F) (P i).toProj) :=
  (h.eval_ranks P hinj).inj hd

theorem eval_surjective (hd : (Fintype.card ι : ℤ) < d) :
    Surjective (fun s : L.sects => fun i => s.val (R := LR.self F) (P i).toProj) :=
  (h.eval_ranks P hinj).surj hd

theorem eval_bijective (hd : d = Fintype.card ι) (hne : ∑ i, P i ≠ a) :
    Bijective (fun s : L.sects => fun i => s.val (R := LR.self F) (P i).toProj) :=
  (h.eval_ranks P hinj).bij hd hne

omit hinj in

theorem jetSeqs_injective (Q : ι → E.Proj F) (hQ : Injective Q)
    (r : ι → ℕ) (hd : d < ↑(∑ i, r i)) : Injective (L.jetSeqs Q r) := by
  simpa using (h.jetSeqs_ranks ((E.project F).symm ∘ Q)
    ((E.project F).symm.injective.comp hQ) r).inj hd

omit hinj in

theorem jetSeqs_surjective (Q : ι → E.Proj F) (hQ : Injective Q)
    (r : ι → ℕ) (hd : ↑(∑ i, r i) < d) : Surjective (L.jetSeqs Q r) := by
  simpa using (h.jetSeqs_ranks ((E.project F).symm ∘ Q)
    ((E.project F).symm.injective.comp hQ) r).surj hd

omit hinj in

theorem jetSeq_injective (q : E.Proj F) {n : ℕ} (hd : d < n) : Injective (L.jetSeq q n) := by
  simpa using (h.jetSeq_ranks ((E.project F).symm q) n).inj hd

omit hinj in

theorem jetSeq_surjective (q : E.Proj F) {n : ℕ} (hd : (n : ℤ) < d) :
    Surjective (L.jetSeq q n) := by
  simpa using (h.jetSeq_ranks ((E.project F).symm q) n).surj hd

omit hinj in

theorem eq_zero_of_van {q : E.Proj F} {n : ℕ} (hd : d < n)
    {s} (hs : s ∈ L.sects) (hv : E.Van q n s) : s = 0 := by
  have : (⟨s,hs⟩ : L.sects) = 0 := by
    apply h.jetSeq_injective q hd
    rw [map_zero, jetSeq_eq_zero]
    exact hv
  exact congrArg Subtype.val this

omit hinj in

theorem eq_zero_of_van_many (Q : ι → E.Proj F) (hQ : Injective Q)
    (r : ι → ℕ) (hd : d < ↑(∑ i, r i))
    {s} (hs : s ∈ L.sects) (hv : ∀ i, E.Van (Q i) (r i) s) : s = 0 := by
  have : (⟨s,hs⟩ : L.sects) = 0 := by
    apply h.jetSeqs_injective Q hQ r hd
    rw [map_zero, jetSeqs_eq_zero]
    exact hv
  exact congrArg Subtype.val this

end HasDiv

end Conjectures.Bsd.SeedEcTower.AG.Line

end

end


/- Adapted from EC/Unary/Bridge.lean -/

section

section

namespace Conjectures.Bsd.SeedEcTower

open AG

theorem unaryStableInput [JetDivision] [CubeLaw] [Unary] : UnaryStableInput where
  eval {_ _} _ _ {_ _ _} h _ {_} _ hι x hi hx := h.eval_bijective x hi hι.symm hx

theorem unaryDivide [JetDivision] : UnaryDivide where
  divide {E F} _ _ {L s} hs {ι} _ x hi hx := by
    simpa using Curve.divide_many_field (fun i => (x i).toProj)
      ((E.project F).injective.comp hi) (fun _ => 1) Finset.univ hs
      (fun i _ => (Curve.van_one_iff_eval _ hs).mpr (hx i))

end Conjectures.Bsd.SeedEcTower

end

end
