-- Adapted from the community proof Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.Stage2 in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob ecdb915c064da8b9a392b0cd2868e61215c3be76.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.Dense
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.ModelTurns
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.DualHeight
import Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.PairedKernel
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.Readout





namespace PinMatch
noncomputable section
open Orbit4 PinnedJet PinBundle FL PinFlag PinTurns PinDense ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G : Subgroup (Sq K n)ˣ}
    {T : TorusChart r G} {w : Fin n → Xr r} {R : Finset (Xr r × Xr r)}
    {Δ : Finset (Xr r)} {p : Xr r → Sq K n} {b : Xr r → Xr r}
    {u v : Xr r → K → G} {B : LAut r} {J : Subgroup (G × G)}

/- The conjugated curve of FL.reflect_positive, retaining its actual parameter. -/
omit [IsAlgClosed K] in
theorem conjugate {a b v : Weight r} (hab : pairing a b = 2) (g : MatGroup n K)
    (hg : g ∈ G) (he : ∀ t, g * T.t t * g⁻¹ = T.t (t * coEval b (wtEval a t)⁻¹))
    {u : K → MatGroup n K} (hu : RootMap T G v u) :
    RootMap T G (reflWeight a b v) (fun x => g⁻¹ * u x * g) := by
  classical
  obtain ⟨hv,h0,hm,hin,hr,⟨F,hF⟩,ht⟩ := hu
  let w := fun x => g⁻¹ * u x * g
  change RootMap T G (reflWeight a b v) w
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact (reflection a b hab).map_ne_zero_iff.mpr hv
  · simp [w,h0]
  · intro x y
    dsimp only [w]
    rw [hm]
    group
  · intro x
    exact G.mul_mem (G.mul_mem (G.inv_mem hg) (hin _)) hg
  · choose p hp using hr
    intro i j
    refine ⟨∑ k, (∑ l, Polynomial.C ((g⁻¹).val i l) * p l k) *
      Polynomial.C (g.val k j),fun x => ?_⟩
    simp only [w,Units.val_mul,Matrix.mul_apply,Polynomial.eval_finsetSum,
      Polynomial.eval_mul,Polynomial.eval_C,hp]
  · let f : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K := fun ij =>
      ∑ k, (∑ l, MvPolynomial.C (g.val ij.1 l) * MvPolynomial.X (l,k)) *
        MvPolynomial.C ((g⁻¹).val k ij.2)
    refine ⟨MvPolynomial.bind₁ f F, fun x => ?_⟩
    have e : (fun ij => MvPolynomial.eval (fun b : Fin n × Fin n => (w x).val b.1 b.2)
        (f ij)) = (fun b : Fin n × Fin n => (u x).val b.1 b.2) := by
      have eq : g * w x * g⁻¹ = u x := by dsimp only [w]; group
      funext ij
      have h := congrArg (fun z : MatGroup n K => z.val ij.1 ij.2) eq
      simp only [Units.val_mul,Matrix.mul_apply] at h
      simpa only [f,map_mul,map_sum,MvPolynomial.eval_C,MvPolynomial.eval_X] using h
    have heval : ∀ z : Fin n × Fin n → K,
        MvPolynomial.eval z (MvPolynomial.bind₁ f F) =
          MvPolynomial.eval (fun i => MvPolynomial.eval z (f i)) F :=
      fun z => MvPolynomial.eval₂Hom_bind₁ (RingHom.id K) z f F
    rw [heval,e,hF]
  · intro t x
    dsimp only [w]
    rw [wt_reflect,← ht,← he]
    group


def Linked (T : TorusChart r G) (J : Subgroup (G × G)) (x : Xr r) :=
  ∃ (y : Xr r) (U V : K → G), RootMap T G x (fun t => (U t).val) ∧
    RootMap T G y (fun t => (V t).val) ∧ ∀ t, (U t,V t) ∈ J

set_option maxHeartbeats 1400000 in
theorem propagation (hg : GeomReductive G) (Q : Xr r → Prop)
    (height : Weight r →+ ℤ) (hr : ∀ x, Positive T G x → height x ≠ 0)
    (ht : ∀ a, extreme (pos T height) a → Q a ∧ ∃ b, CorootIn T G a b ∧ ∀ x, Q x → Q (reflWeight a b x)) :
    ∀ x, Positive T G x → Q x := by
  classical
  let P := pos T height
  let both := fun a => Q a ∧ Q (-a)
  let M := {a ∈ P | ¬ both a}
  let S := P ∪ (fun x => -x) '' P
  have hf : P.Finite := (finite_occurs T G).subset (fun _ hx => positive_occurs hx.1)
  have hp : ∀ a ∈ P, 0 < height a := fun _ hx => hx.2
  have hgneg {a} (ha : Positive T G a) : Positive T G (-a) :=
    pos_neg T (L := G) (reflection_exists hg T).coroot ha
  have cov (x) (hx : Positive T G x) : x ∈ P ∨ -x ∈ P := by
    rcases lt_or_gt_of_ne (hr x hx) with hn|hn
    · exact Or.inr ⟨hgneg hx,by rw [map_neg]; exact neg_pos.mpr hn⟩
    · exact Or.inl ⟨hx,hn⟩
  have iffS (x) : x ∈ S ↔ Positive T G x := by
    constructor
    · rintro (hx|⟨y,hy,rfl⟩)
      · exact hx.1
      · exact hgneg hy.1
    · intro hx
      exact (cov x hx).imp_right fun h => ⟨-x,h,neg_neg x⟩
  have red := roots_reduced T hg.2.1 hg.1 (fun {_} {_} hu => PinLines.full hg hu)
  have emp : M = ∅ := by
    refine no_missing P M height hf hp (fun _ h => h.1)
      (fun _ ha _ hb => red _ ha.1 _ hb.1) ?_
    intro a ha
    obtain ⟨hal,d,hd,hstep⟩ := ht a ha
    let e := reflection a d hd.1
    have sq : ∀ x, e (e x) = x := reflWeight_sq hd.1
    have hh (x) (hx : Q x) : Q (e x) := hstep x hx
    have eqn : e a = -a := reflection_self hd.1
    have hboth : both a := ⟨hal,by rw [← eqn]; exact hh a hal⟩
    refine ⟨e,eqn,onto_of_square e M sq ?_,onto_of_square e S sq ?_⟩
    · intro x hx
      have hxg := reflect_positive T le_rfl hd hx.1.1
      refine ⟨?_,?_⟩
      · rcases cov (e x) hxg with h|h
        · exact h
        have he : x + -(e x) = pairing x d • a := by
          change x + -(x - pairing x d • a) = pairing x d • a
          abel
        have hsum := congrArg height he
        rw [map_add,map_zsmul,zsmul_eq_mul] at hsum
        have hpos : 0 < pairing x d := by
          have hgt := add_pos (hp x hx.1) (hp _ h)
          rw [hsum] at hgt
          exact pos_of_mul_pos_left hgt (hp a ha.1).le
        exact False.elim (hx.2 ((ha.2 x _ hx.1 h _ hpos he).symm ▸ hboth))
      · intro h
        have h1 := hh _ h.1
        have h2 := hh _ h.2
        rw [sq] at h1
        rw [map_neg,sq] at h2
        exact hx.2 ⟨h1,h2⟩
    · intro x hx
      exact (iffS _).mpr (reflect_positive T le_rfl hd ((iffS _).mp hx))
  have covers (x) (hx : x ∈ P) : both x := by
    by_contra hn
    have : x ∈ M := ⟨hx,hn⟩
    rw [emp] at this
    exact this
  intro x hx
  rcases cov x hx with h|h
  · exact (covers x h).1
  · simpa only [neg_neg] using (covers _ h).2


omit [IsAlgClosed K] in
theorem linked_conj {a b c d x : Xr r} (h1 : pairing a b = 2) (h2 : pairing c d = 2)
    {g h : G} (gh : (g,h) ∈ J)
    (he : ∀ t, g.val * T.t t * g.val⁻¹ = T.t (t * coEval b (wtEval a t)⁻¹))
    (hf : ∀ t, h.val * T.t t * h.val⁻¹ = T.t (t * coEval d (wtEval c t)⁻¹))
    (hx : Linked T J x) : Linked T J (reflWeight a b x) := by
  obtain ⟨y,U,V,hU,hV,hy⟩ := hx
  exact ⟨reflWeight c d y,fun t => g⁻¹*U t*g,fun t => h⁻¹*V t*h,
    conjugate h1 _ g.property he hU,conjugate h2 _ h.property hf hV,
    fun t => J.mul_mem (J.mul_mem (J.inv_mem gh) (hy t)) gh⟩

set_option maxHeartbeats 1300000 in
theorem matched (hg : GeomReductive G) (H : Weight r →+ ℤ)
    (hr : ∀ a, Positive T G a → H a ≠ 0)
    (he : ∀ a, extreme (PinDense.pos T H) a → a ∈ Δ)
    (hb : ∀ a ∈ Δ, B a ∈ Δ)
    (hu : ∀ a ∈ Δ, FullPair T w a (b a) (p a) (u a) (v a)) :
    ∀ a, Positive T G a → Linked T (PinPair.J G w Δ B u v) a := by
  let J := PinPair.J G w Δ B u v
  refine propagation hg _ H hr ?_
  intro a ha
  have hi := he a ha
  have h1 := hu a hi
  have h2 := hu _ (hb a hi)
  have hp (s : K) : (u a s,u (B a) s) ∈ J :=
    Subgroup.subset_closure (Or.inr (Or.inl ⟨⟨a,hi⟩,s,rfl⟩))
  have hn (s : K) : (v a s,v (B a) s) ∈ J :=
    Subgroup.subset_closure (Or.inr (Or.inr ⟨⟨a,hi⟩,s,rfl⟩))
  have hturn : (turn (u a) (v a) 1,turn (u (B a)) (v (B a)) 1) ∈ J :=
    J.mul_mem (J.mul_mem (hp _) (hn _)) (hp _)
  exact ⟨⟨B a,u a,u (B a),h1.pos,h2.pos,hp⟩,b a,
    h1.in_subgroup G (fun s => (u a s).property) (fun s => (v a s).property),
    fun _ hx => linked_conj h1.pair h2.pair hturn (h1.reflect 1) (h2.reflect 1) hx⟩

end
end PinMatch





namespace PinCross
noncomputable section
open FL ST PI PI.SS Orbit4 PinnedJet PinBundle PinHeight PinFlag
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (Sq K n)ˣ}
    {w : Fin n → Xr r} {R : Finset (Xr r × Xr r)}
    {a b c d : Xr r} {T : TorusChart r G} {H : Weight r →+ ℤ}

def mixed (a c : Weight r) : Set (Weight r) :=
  {x | ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ x = i • a + j • (-c)}

theorem mix_add (a c : Weight r) : additive (mixed a c) := by
  rintro _ ⟨i,j,hi,hj,rfl⟩ _ ⟨m,n,hm,hn,rfl⟩
  refine ⟨i+m,j+n,by omega,by omega,?_⟩
  rw [add_smul,add_smul]
  abel

theorem mix_reverse {x : Weight r} (hx : x ∈ mixed a c) : -x ∈ mixed c a := by
  obtain ⟨i,j,hi,hj,rfl⟩ := hx
  exact ⟨j,i,hj,hi,by simp [smul_neg]⟩

theorem realizes (A : Weight r →+ ℤ) :
    ∃ v : Weight r, ∀ x, pairing x v = A x := by
  refine ⟨fun i => A (Pi.single i 1),?_⟩
  intro x
  have he : ∑ i, x i • (Pi.single i (1:ℤ) : Weight r) = x := by
    funext a
    simp [Finset.sum_apply, Pi.single_apply]
  have hh := congrArg (fun y => A y) he
  change A _ = A _ at hh
  rw [map_sum] at hh
  simp only [map_zsmul] at hh
  simpa only [pairing,zsmul_eq_mul,Int.cast_id] using hh

variable [IsAlgClosed K]

theorem sign (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (hreg : ∀ x, Positive T G x → H x ≠ 0)
    (ha : extreme (chamber T H) a) (hab : (a,b) ∈ R)
    (hc : c ∈ chamber T H) (hne : c ≠ a) {x} (hx : x ∈ mixed a c) :
    H (reflWeight a b x) < H (reflWeight a b a) ∧ H (reflWeight a b a) < 0 := by
  let e := reflection a b (pair_of_mem h hab)
  have h1 : H (e a) < 0 := by rw [show e a = -a from reflection_self _,map_neg]; exact neg_neg_of_pos ha.1.2
  have h2 : 0 < H (e c) := stays_positive h ht hreg ha hab hc hne
  refine ⟨?_,h1⟩
  obtain ⟨i,j,hi,hj,rfl⟩ := hx
  change H (e _) < H (e a)
  rw [map_add,map_nsmul,map_nsmul,map_neg,map_add,map_nsmul,map_nsmul,map_neg]
  simp only [nsmul_eq_mul]
  have hi' : (1:ℤ) ≤ i := by omega
  have hj' : (0:ℤ) < j := by omega
  nlinarith

theorem forbidden (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (hreg : ∀ x, Positive T G x → H x ≠ 0)
    (ha : extreme (chamber T H) a) (hab : (a,b) ∈ R)
    (hc : c ∈ chamber T H) (hne : c ≠ a) {x} (hx : x ∈ mixed a c) :
    x ∉ chamber T H := by
  intro hz
  obtain ⟨h1,h2⟩ := sign h ht hreg ha hab hc hne hx
  have hxne : x ≠ a := by rintro rfl; exact (lt_irrefl _ h1)
  exact (not_lt_of_ge (stays_positive h ht hreg ha hab hz hxne).le) (h1.trans h2)


/-- Mixed root directions cannot carry a nontrivial flow. -/
theorem mixed_bot (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (hreg : ∀ x, Positive T G x → H x ≠ 0)
    (ha : extreme (chamber T H) a) (hab : (a,b) ∈ R)
    (hc : extreme (chamber T H) c) (hcd : (c,d) ∈ R) (hne : c ≠ a) :
    flow T G (mixed a c) (mix_add a c) = ⊥ := by
  let e := reflection a b (pair_of_mem h hab)
  let A : Weight r →+ ℤ := -(H.comp e.toAddMonoidHom)
  obtain ⟨v,hv⟩ := realizes A
  have dir' (x) (hx : x ∈ mixed a c) : 0 < pairing x v := by
    obtain ⟨h1,h2⟩ := sign h ht hreg ha hab hc.1 hne hx
    rw [hv]
    exact neg_pos.mpr (h1.trans h2)
  have gr := PinLines.geom h
  have st := stable_of_le T.inside
  have hn (x) (hx : x ∈ mixed a c) : ¬ occurs T G x := by
    intro ho
    have h0 : x ≠ 0 := by
      rintro rfl
      have hpos := dir' 0 hx
      simp [pairing] at hpos
    have hp := PinLines.positive gr h0 ho
    rcases lt_or_gt_of_ne (hreg x hp) with hneg|hpos
    · have hm := pos_neg T (L:=G) (reflection_exists gr T).coroot hp
      exact forbidden h ht hreg hc hcd ha.1 (Ne.symm hne) (mix_reverse hx)
        ⟨hm,by rw [map_neg]; exact neg_pos.mpr hneg⟩
    · exact forbidden h ht hreg ha hab hc.1 hne hx ⟨hp,hpos⟩
  have hbi : ZIrreducible (⊥ : Subgroup (MatGroup n K)) := by
    rintro p q ⟨x,hx,hp⟩ ⟨y,hy,hq⟩
    rw [Subgroup.mem_bot] at hx hy
    exact ⟨1,Subgroup.one_mem _,hx ▸ hp,hy ▸ hq⟩
  have hbc : ZClosed (⊥ : Subgroup (MatGroup n K)) := by
    intro g hg
    rw [Subgroup.mem_bot]
    apply Units.ext
    exact sub_eq_zero.mp (show g.val - 1 = 0 from
      (Submodule.mem_bot K).mp (obs_closed (H := ⊥) ⊥ true (by
        intro x hx
        rw [Subgroup.mem_bot] at hx
        subst x
        simp) _ hg))
  symm
  apply equal_of_tangent bot_le hbc hbi (flow_irred st _ v dir')
  intro X hx
  obtain ⟨d',f,he,hf⟩ := decomp T _ (flow_stable st (mix_add a c)) X hx
  rw [← he]
  apply Submodule.sum_mem
  intro k hk
  by_cases h0 : f k = 0
  · rw [h0]
    exact Submodule.zero_mem _
  have ho : occurs T (flow T G (mixed a c) (mix_add a c)) k := ⟨_,(hf k hk).1,h0,(hf k hk).2⟩
  exact False.elim (hn k (occurs_flow_mem ho) (occurs_mono (flow_le _ _ _ _) ho))


omit [IsAlgClosed K] in
theorem right_support {x : MatGroup n K} {s : Set (Weight r)}
    {p : ST.Mat n K} (hp : p ∈ supported T (mixed a c))
    (hx : x.val - 1 ∈ supported T s)
    (hs : ∀ i ∈ mixed a c, ∀ j ∈ s, i+j ∈ mixed a c) :
    p * x.val ∈ supported T (mixed a c) := by
  have h := support_product hs hp hx
  rw [mul_sub,mul_one] at h
  simpa only [sub_add_cancel] using (supported T (mixed a c)).add_mem h hp

theorem mixed_commute (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (hreg : ∀ x, Positive T G x → H x ≠ 0)
    (ha : extreme (chamber T H) a) (hab : (a,b) ∈ R)
    (hc : extreme (chamber T H) c) (hcd : (c,d) ∈ R) (hne : c ≠ a)
    {U V : K → MatGroup n K} (hu : RootMap T G a U) (hv : RootMap T G (-c) V)
    (s t : K) : Commute (U s) (V t) := by
  let u := U s
  let v := V t
  have ux : u ∈ stream T G a := root_in_stream (PinLines.geom h).1 hu s
  have vx : v ∈ stream T G (-c) := root_in_stream (PinLines.geom h).1 hv t
  have hmix : ∀ i ∈ ray a, ∀ j ∈ ray (-c), i+j ∈ mixed a c := by
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    exact ⟨i,j,hi,hj,rfl⟩
  have p1 := support_product hmix ux.2.1 vx.2.1
  have p2 := support_product
    (fun i hi j hj => (add_comm j i) ▸ hmix j hj i hi) vx.2.1 ux.2.1
  have hp : u.val*v.val - v.val*u.val ∈ supported T (mixed a c) := by
    have h0 := (supported T (mixed a c)).sub_mem p1 p2
    simp only [sub_mul,mul_sub,one_mul,mul_one] at h0
    convert h0 using 1
    abel
  have hp' := right_support hp (x:=u⁻¹) ux.2.2 (by
    rintro _ ⟨i,j,hi,hj,rfl⟩ _ ⟨k,hk,rfl⟩
    refine ⟨i+k,j,by omega,hj,?_⟩
    rw [add_smul]
    abel)
  have hp'' := right_support hp' (x:=v⁻¹) vx.2.2 (by
    rintro _ ⟨i,j,hi,hj,rfl⟩ _ ⟨k,hk,rfl⟩
    refine ⟨i,j+k,hi,by omega,?_⟩
    rw [add_smul,add_assoc])
  have hz : (0 : Weight r) ∉ mixed a c := by
    intro h0
    obtain ⟨h1,h2⟩ := sign h ht hreg ha hab hc.1 hne h0
    have hle := h1.trans h2
    change H (reflection a b (pair_of_mem h hab) 0) < 0 at hle
    simp at hle
  have hmem : u*v*u⁻¹*v⁻¹ ∈ flow T G (mixed a c) (mix_add a c) := by
    apply (mem_flow_iff (mix_add a c) hz _).mpr
    refine ⟨G.mul_mem (G.mul_mem (G.mul_mem ux.1 vx.1) (G.inv_mem ux.1)) (G.inv_mem vx.1),?_⟩
    rw [sub_mul,sub_mul,mul_assoc v.val u.val,show u.val * (u⁻¹).val = 1 from u.val_inv,
      mul_one,show v.val * (v⁻¹).val = 1 from v.val_inv] at hp''
    exact hp''
  rw [mixed_bot h ht hreg ha hab hc hcd hne,Subgroup.mem_bot,mul_inv_eq_one,mul_inv_eq_iff_eq_mul] at hmem
  exact hmem

end
end PinCross



namespace PinExtreme
noncomputable section
open FL Orbit4 PinnedJet PinBundle PinHeight
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ} {G : Subgroup (Sq K n)ˣ}
    {w : Fin n → Xr r} {R : Finset (Xr r × Xr r)}
    {a b c d : Xr r} {T : TorusChart r G} {H : Weight r →+ ℤ}

/-- The product of the two reflections would strictly increase the first
coefficient on a nonempty finite sector if both pairings were at least 2. -/
theorem small_pair (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (ha : a ∈ chamber T H) (hab : (a,b) ∈ R)
    (hc : c ∈ chamber T H) (hcd : (c,d) ∈ R) (hne : a ≠ c) :
    pairing a d < 2 ∨ pairing c b < 2 := by
  by_contra! hpq
  let A := {x | Positive T G x}
  have hf : A.Finite := (finite_occurs T G).subset (fun _ hx => positive_occurs hx)
  let f := fun z : ℤ × ℤ => z.1 • a - z.2 • c
  have gr := PinLines.geom h
  have red := roots_reduced T gr.2.1 gr.1 (fun {_} {_} hu => PinLines.full gr hu)
  have compare (x y : ℤ × ℤ) (he : f x = f y) : x.1 ≤ y.1 := by
    by_contra! hh
    have hs : (x.1-y.1) • a = (x.2-y.2) • c := by
      change x.1 • a - x.2 • c = y.1 • a - y.2 • c at he
      rw [sub_smul,sub_smul]
      calc
        x.1 • a - y.1 • a = x.1 • a - x.2 • c + (x.2 • c - y.1 • a) := by abel
        _ = x.2 • c - y.2 • c := by rw [he]; abel
    have hH := congrArg H hs
    rw [map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul] at hH
    simp only [Int.cast_id] at hH
    have hm : 0 < (x.2-y.2) * H c := by rw [← hH]; exact mul_pos (sub_pos.mpr hh) ha.2
    exact hne (red a ha.1 c hc.1 _ _ (sub_pos.mpr hh) (pos_of_mul_pos_left hm hc.2.le) hs)
  have fi : Function.Injective f := by
    intro x y hxy
    have hx := le_antisymm (compare _ _ hxy) (compare _ _ hxy.symm)
    unfold f at hxy
    rw [hx,sub_right_inj] at hxy
    have hy := congrArg H hxy
    rw [map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul] at hy
    exact Prod.ext hx (mul_right_cancel₀ hc.2.ne' hy)
  let S := {z : ℤ × ℤ | f z ∈ A ∧ 0 ≤ z.2 ∧ z.2 < z.1}
  have hsf : S.Finite := (hf.preimage fi.injOn).subset (fun _ hx => hx.1)
  have h1 : (1,0) ∈ S := by
    exact ⟨by simpa [f,A] using ha.1,le_rfl,by decide⟩
  obtain ⟨⟨i,j⟩,⟨hm,hj,hij⟩,hmax⟩ := hsf.exists_maximalFor Prod.fst S ⟨_,h1⟩
  change j < i at hij
  change 0 ≤ j at hj
  let k := i * pairing a d - j
  let l := k * pairing c b - i
  have hik : i < k := by unfold k; nlinarith [mul_le_mul_of_nonneg_left hpq.1 (show 0 ≤ i by omega)]
  have hkl : k < l := by unfold l; nlinarith [mul_le_mul_of_nonneg_left hpq.2 (show 0 ≤ k by omega)]
  have ref (m n : ℤ) (x y z : Weight r) (hz : pairing y z = 2) :
      reflWeight y z (m • x - n • y) = m • x - (m * pairing x z - n) • y := by
    have eq : pairing (m • x - n • y) z = m * pairing x z - n * 2 := by
      rw [pair_sub_mul,hz]
      simp [pairing,Pi.smul_apply,Finset.mul_sum,mul_assoc]
    unfold reflWeight
    rw [eq,sub_sub,← add_smul,show n + (m * pairing x z - n * 2) = m * pairing x z - n by ring]
  have hp : Positive T G (i • a - j • c) := hm
  have hq := reflect_positive T le_rfl ((mem_data h ht).mp hcd).2 hp
  rw [ref i j a c d (pair_of_mem h hcd)] at hq
  have hq' : Positive T G (k • c - i • a) := by
    rw [← neg_sub]
    exact pos_neg T (L:=G) (reflection_exists gr T).coroot hq
  have hu := reflect_positive T le_rfl ((mem_data h ht).mp hab).2 hq'
  rw [ref k i c a b (pair_of_mem h hab)] at hu
  have hnew : (l,k) ∈ S := by
    refine ⟨?_,by change 0 ≤ k; omega,hkl⟩
    change Positive T G (l • a - k • c)
    rw [← neg_sub]
    exact pos_neg T (L:=G) (reflection_exists gr T).coroot hu
  exact (hik.trans hkl).not_ge (hmax hnew (hik.trans hkl).le)

theorem other_pos (h : Model G w R) (hab : (a,b) ∈ R) (hcd : (c,d) ∈ R)
    (hp : 0 < pairing c b) : 0 < pairing a d := by
  have hz : gram R a c = gram R c a := by
    change (∑ p ∈ R, pairing c p.2 * pairing a p.2) = ∑ p ∈ R, pairing a p.2 * pairing c p.2
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  have hgram : 0 < gram R a c := by
    have he := gram_eq h hab c
    have hm := mul_pos (show 0 < pairing b c from by rw [pairing_comm]; exact hp) (gram_pos h hab)
    rw [← he,← hz] at hm
    omega
  have hq : 0 < pairing a d := by
    have he := gram_eq h hcd a
    rw [pairing_comm d a] at he
    have hpos : 0 < 2 * gram R a c := by omega
    rw [he] at hpos
    exact pos_of_mul_pos_left hpos (gram_pos h hcd).le
  exact hq

theorem subtract (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (ha : a ∈ chamber T H) (hab : (a,b) ∈ R)
    (hc : c ∈ chamber T H) (hcd : (c,d) ∈ R) (hne : a ≠ c)
    (hp : 0 < pairing c b) : Positive T G (c-a) := by
  have gr := PinLines.geom h
  have hq := other_pos h hab hcd hp
  rcases small_pair h ht ha hab hc hcd hne with h0|h0
  · have e := reflect_positive T le_rfl ((mem_data h ht).mp hcd).2 ha.1
    rw [reflWeight,show pairing a d = 1 by omega,one_smul] at e
    rw [← neg_sub]
    exact pos_neg T (L:=G) (reflection_exists gr T).coroot e
  · have e := reflect_positive T le_rfl ((mem_data h ht).mp hab).2 hc.1
    rwa [reflWeight,show pairing c b = 1 by omega,one_smul] at e

theorem peel {S : Set (Weight r)} (ha : a ∈ S) (hb : pairing a b = 2)
    (hnd : ∀ x ∈ S, ∀ y ∈ S, a ≠ x+y)
    (red : ∀ x ∈ S, ∀ k : ℤ, 0 < k → x = k • a → x = a)
    (smaller : ∀ x ∈ S, x ≠ a → 0 < pairing x b → x-a ∈ S) : extreme S a := by
  refine ⟨ha,?_⟩
  have step (m : ℕ) : ∀ (x y : Weight r), x ∈ S → y ∈ S →
      ∀ k : ℤ, 0 < k → k ≤ m → x+y = k • a → x = a := by
    induction m with
    | zero => intro x y hx hy k hk hmk; omega
    | succ m ih =>
      intro x y hx hy k hk hmk he
      have h1 : 1 < k := by
        by_contra hh
        rw [show k = 1 by omega,one_smul] at he
        exact hnd x hx y hy he.symm
      by_cases hxa : x = a
      · exact hxa
      by_cases hya : y = a
      · rw [hya] at he
        exact red x hx (k-1) (by omega)
          (by rw [sub_smul,one_smul,← he,add_sub_cancel_right])
      have hz : 0 < pairing x b + pairing y b := by
        rw [← pair_add,he,show pairing (k • a) b = k * pairing a b by
          simp [pairing,Pi.smul_apply,Finset.mul_sum,mul_assoc],hb]
        omega
      by_cases hpx : 0 < pairing x b
      · have hm := smaller x hx hxa hpx
        have eq : y + (x-a) = (k-1) • a := by rw [sub_smul,one_smul,← he]; abel
        exact False.elim (hya (ih y _ hy hm (k-1) (by omega) (by omega) eq))
      · have hm := smaller y hy hya (by omega)
        have eq : x + (y-a) = (k-1) • a := by rw [sub_smul,one_smul,← he]; abel
        exact ih x _ hx hm (k-1) (by omega) (by omega) eq
  intro x y hx hy k hk he
  exact step k.toNat x y hx hy k hk (by omega) he

theorem indecomp_extreme (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (hreg : ∀ x, Positive T G x → H x ≠ 0)
    (ha : a ∈ chamber T H)
    (hnd : ∀ x ∈ chamber T H, ∀ y ∈ chamber T H, a ≠ x+y) :
    extreme (chamber T H) a := by
  obtain ⟨b,hab⟩ := (mem_root h ht).mp ha.1
  have gr := PinLines.geom h
  have red := roots_reduced T gr.2.1 gr.1 (fun {_} {_} hu => PinLines.full gr hu)
  have smaller (x) (hx : x ∈ chamber T H) (hne : x ≠ a)
      (hpos : 0 < pairing x b) : x-a ∈ chamber T H := by
    obtain ⟨d,hd⟩ := (mem_root h ht).mp hx.1
    have hh := subtract h ht ha hab hx hd (Ne.symm hne) hpos
    refine ⟨hh,?_⟩
    rcases lt_or_gt_of_ne (hreg _ hh) with hl|hl
    · have hn : -(x-a) ∈ chamber T H :=
        ⟨pos_neg T (L:=G) (reflection_exists gr T).coroot hh,by rw [map_neg]; exact neg_pos.mpr hl⟩
      exact False.elim (hnd x hx _ hn (by abel))
    · exact hl
  refine peel ha (pair_of_mem h hab) hnd ?_ smaller
  intro x hx k hk he
  exact red x hx.1 a ha.1 1 k (by decide) hk (by rw [one_smul,he])

theorem cor_unique (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (ha : a ∈ chamber T H) (hab : (a,b) ∈ R)
    (hc : c ∈ chamber T H) (hcb : (c,b) ∈ R) : a = c := by
  by_contra hn
  have hh := small_pair h ht ha hab hc hcb hn
  rw [pair_of_mem h hab,pair_of_mem h hcb] at hh
  omega

theorem neg_pair (h : Model G w R) (hab : (a,b) ∈ R) : (-a,-b) ∈ R := by
  have hh := closed_pairs h hab hab
  have hp := pair_of_mem h hab
  have hq : pairing b a = 2 := (pairing_comm b a).trans hp
  rwa [show reflWeight a b a = -a from reflection_self hp,
    show reflWeight b a b = -b from reflection_self hq] at hh

def dualP (R : Finset (Xr r × Xr r)) (v : Xr r) : Set (Xr r) :=
  {d | ∃ c, (c,d) ∈ R ∧ 0 < pairing d v}

theorem dual_reduced (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    {v : Xr r} (ha : a ∈ chamber T (gram R v)) (hab : (a,b) ∈ R)
    (hd : d ∈ dualP R v) (k : ℤ) (hk : 0 < k) (he : d = k • b) : d = b := by
  obtain ⟨x,hxd,hdp⟩ := hd
  have hc : x ∈ chamber T (gram R v) :=
    ⟨(mem_root h ht).mpr ⟨_,hxd⟩,(gram_sign h hxd v).1.mpr hdp⟩
  have hd1 : pairing b x * k = 2 := by
    have hm := pair_of_mem h hxd
    rw [pairing_comm x d,he,show pairing (k • b) x = k * pairing b x by
      simp [pairing,Pi.smul_apply,Finset.mul_sum,mul_assoc]] at hm
    rwa [mul_comm]
  have hy := neg_pair h (closed_pairs h hxd hab)
  rw [show -reflWeight d x b = b by
    unfold reflWeight
    rw [he,smul_smul,hd1,show (2:ℤ) = 1+1 by decide,add_smul,one_smul]
    abel] at hy
  have hy' : -reflWeight x d a ∈ chamber T (gram R v) :=
    ⟨(mem_root h ht).mpr ⟨_,hy⟩,(gram_sign h hy v).1.mpr ((gram_sign h hab v).1.mp ha.2)⟩
  have hq := cor_unique h ht ha hab hy' hy
  have hp : pairing a d = k*2 := by
    rw [pairing_comm a d,he,show pairing (k • b) a = k * pairing b a by
      simp [pairing,Pi.smul_apply,Finset.mul_sum,mul_assoc],
      pairing_comm b a,pair_of_mem h hab]
  have hm : (2:ℤ) • a = (k*2) • x := by
    unfold reflWeight at hq
    rw [hp,neg_sub] at hq
    rw [show (2:ℤ) • a = a+a by rw [show (2:ℤ) = 1+1 by decide,add_smul,one_smul]]
    exact (eq_sub_iff_add_eq.mp hq)
  have gr := PinLines.geom h
  have heq := roots_reduced T gr.2.1 gr.1
    (fun {_} {_} hu => PinLines.full gr hu) a ha.1 x hc.1 2 (k*2) (by decide) (by omega) hm
  rw [← heq] at hxd
  exact unique h hxd hab


theorem dual_extreme (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    {v : Xr r} (hreg : ∀ x, Positive T G x → gram R v x ≠ 0)
    (ha : a ∈ chamber T (gram R v)) (hab : (a,b) ∈ R)
    (hnd : ∀ x ∈ dualP R v, ∀ y ∈ dualP R v, b ≠ x+y) :
    extreme (dualP R v) b := by
  have hb : b ∈ dualP R v := ⟨a,hab,(gram_sign h hab v).1.mp ha.2⟩
  refine peel hb ((pairing_comm b a).trans (pair_of_mem h hab)) hnd
    (fun _ hx k hk he => dual_reduced h ht ha hab hx k hk he) ?_
  rintro d ⟨c,hcd,hp⟩ hne hpos
  have hc : c ∈ chamber T (gram R v) :=
    ⟨(mem_root h ht).mpr ⟨_,hcd⟩,(gram_sign h hcd v).1.mpr hp⟩
  have hne' : a ≠ c := by rintro rfl; exact hne (PinHeight.unique h hcd hab)
  have hu : 0 < pairing a d := by rwa [pairing_comm a d]
  have hv := other_pos h hcd hab hu
  have hx : ∃ x, (x,d-b) ∈ R := by
    rcases small_pair h ht ha hab hc hcd hne' with h0|h0
    · have hh := closed_pairs h hab hcd
      rw [show reflWeight b a d = d-b by
        rw [reflWeight,pairing_comm d a,show pairing a d = 1 by omega,one_smul]] at hh
      exact ⟨_,hh⟩
    · have hh := neg_pair h (closed_pairs h hcd hab)
      rw [show -reflWeight d c b = d-b by
        rw [reflWeight,pairing_comm b c,show pairing c b = 1 by omega,one_smul,neg_sub]] at hh
      exact ⟨_,hh⟩
  obtain ⟨x,hx⟩ := hx
  have hn := (gram_sign h hx v).2.mp (hreg _ ((mem_root h ht).mpr ⟨_,hx⟩))
  rcases lt_or_gt_of_ne hn with hneg|hpos'
  · have hy : -(d-b) ∈ dualP R v := by
      refine ⟨_,neg_pair h hx,?_⟩
      change 0 < height v (-(d-b))
      rw [map_neg]
      exact neg_pos.mpr hneg
    exact False.elim (hnd d ⟨c,hcd,hp⟩ _ hy (by abel))
  · exact ⟨_,hx,hpos'⟩

theorem transfer (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    {v : Xr r} (hreg : ∀ x, Positive T G x → gram R v x ≠ 0)
    (ha : a ∈ chamber T (gram R v)) (hab : (a,b) ∈ R)
    (he : extreme (dualP R v) b) :
    extreme (chamber T (gram R v)) a := by
  let H := gram R v
  have keep (c) (hc : c ∈ chamber T H) (hne : c ≠ a) :
      0 < H (reflWeight a b c) := by
    obtain ⟨d,hcd⟩ := (mem_root h ht).mp hc.1
    have hm := closed_pairs h hab hcd
    have hr : H (reflWeight a b c) ≠ 0 := hreg _ ((mem_root h ht).mpr ⟨_,hm⟩)
    by_contra hn
    have hs := lt_of_le_of_ne (le_of_not_gt hn) hr
    have hp : d ∈ dualP R v := ⟨c,hcd,(gram_sign h hcd v).1.mp hc.2⟩
    have hq : -reflWeight b a d ∈ dualP R v := by
      have hm' := neg_pair h hm
      refine ⟨_,hm',(gram_sign h hm' v).1.mp ?_⟩
      rw [map_neg]
      exact neg_pos.mpr hs
    have eq : d + -reflWeight b a d = pairing d a • b := by unfold reflWeight; abel
    have ht' := congrArg (height v) eq
    rw [map_add,map_zsmul,zsmul_eq_mul] at ht'
    have hp' : 0 < height v d + height v (-reflWeight b a d) := by
      exact add_pos (Exists.choose_spec (show ∃ c, (c,d) ∈ R ∧ 0 < pairing d v from hp)).2
        (Exists.choose_spec (show ∃ z, (z,-reflWeight b a d) ∈ R ∧ 0 < pairing (-reflWeight b a d) v from hq)).2
    rw [ht'] at hp'
    have eq' := he.2 d _ hp hq _ (pos_of_mul_pos_left hp' (show 0 < height v b from
      (gram_sign h hab v).1.mp ha.2).le) eq
    rw [eq'] at hcd
    exact hne (cor_unique h ht hc hcd ha hab)
  apply indecomp_extreme h ht hreg ha
  intro x hx y hy hxy
  have hH := congrArg H hxy
  rw [map_add] at hH
  have hxne : x ≠ a := by
    rintro rfl
    exact hy.2.ne' (add_left_cancel (hH.symm.trans (add_zero _).symm))
  have hyne : y ≠ a := by
    rintro rfl
    exact hx.2.ne' (add_right_cancel (hH.symm.trans (zero_add _).symm))
  let e := reflection a b (pair_of_mem h hab)
  have hp : 0 < H (e x) + H (e y) := add_pos (keep _ hx hxne) (keep _ hy hyne)
  rw [← map_add,← map_add,← hxy,show e a = -a from reflection_self _,map_neg] at hp
  exact (neg_neg_of_pos ha.2).not_ge hp.le

theorem primary_iff (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (v : Xr r) (hv : ∀ q ∈ R, PinCheck.dot q.1 v ≠ 0) (x : Xr r) :
    x ∈ (chosen R v).image Prod.fst ↔ extreme (chamber T (height v)) x := by
  classical
  refine ⟨?_,(primary h ht v hv).2 x⟩
  intro hx
  obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_image.mp hx
  unfold chosen at hp
  simp only [Finset.mem_filter] at hp
  obtain ⟨⟨hab,hpos⟩,hn⟩ := hp
  refine indecomp_extreme h ht (primary h ht v hv).1
    ⟨(mem_root h ht).mpr ⟨b,hab⟩,hpos⟩ ?_
  intro c hc d hd
  obtain ⟨i,hi⟩ := (mem_root h ht).mp hc.1
  obtain ⟨j,hj⟩ := (mem_root h ht).mp hd.1
  exact hn (c,i) ⟨hi,hc.2⟩ (d,j) ⟨hj,hd.2⟩

theorem dual_iff {D : Finset (Xr r × Xr r)}
    (h : Model G w (D.image Prod.swap)) (ht : ∀ t, (T.t t).val = tor w t)
    (v : Xr r) (hv : ∀ q ∈ D, PinCheck.dot q.1 v ≠ 0) (x : Xr r) :
    x ∈ (chosen D v).image Prod.snd ↔
    extreme (chamber T (gram (D.image Prod.swap) v)) x := by
  classical
  obtain ⟨hreg,hsub⟩ := dual h ht v hv
  refine ⟨?_,hsub x⟩
  intro hx
  obtain ⟨⟨b,a⟩,hp,rfl⟩ := Finset.mem_image.mp hx
  unfold chosen at hp
  simp only [Finset.mem_filter] at hp
  obtain ⟨⟨hab,hpos⟩,hn⟩ := hp
  have hh : (a,b) ∈ D.image Prod.swap := swap_iff.mpr hab
  have ha : a ∈ chamber T (gram (D.image Prod.swap) v) :=
    ⟨(mem_root h ht).mpr ⟨_,hh⟩,(gram_sign h hh v).1.mpr hpos⟩
  apply transfer h ht hreg ha hh
  apply dual_extreme h ht hreg ha hh
  rintro c ⟨i,hi,hc⟩ d ⟨j,hj,hd⟩
  exact hn (c,i) ⟨swap_iff.mp hi,hc⟩ (d,j) ⟨swap_iff.mp hj,hd⟩

end
end PinExtreme






namespace PinPeel
noncomputable section
open Orbit4 PinnedJet PinBundle MvPolynomial
open ResearchSupport.Defs.Ramanujan.PinOnlyC3

variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (Sq K n)ˣ}
    {w : Fin n → Xr r} {R : Finset (Xr r × Xr r)}
    {a : Xr r} {T : TorusChart r G} {J : Subgroup (G × G)}
    {F H : G → G}

def Both (F : G → G) := polynomial F ∧ polynomial (fun y => (F y)⁻¹)

theorem both_one : Both (fun _ : G => (1 : G)) := by
  have h : polynomial (fun _ : G => (1 : G)) := by
    intro i j
    exact ⟨C ((1 : Sq K n) i j),fun _ => eval_C _⟩
  exact ⟨h,by simpa only [inv_one] using h⟩

theorem Both.mul (hf : Both F) (hh : Both H) :
    Both (fun y => F y * H y) := by
  refine ⟨mul_poly hf.1 hh.1,?_⟩
  simp only [mul_inv_rev]
  exact mul_poly hh.2 hf.2

theorem both_root {V : K → G} (hv : RootMap T G a (fun t => (V t).val))
    (p : Input K n) : Both (fun z => V (eval (coords z) p)) := by
  have hi (t : K) : (V t)⁻¹ = V (-t) := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    exact (hv.2.2.1 t (-t)).symm.trans (by rw [add_neg_cancel];exact hv.2.1)
  refine ⟨root_poly (a := a) (U := fun _ => V) hv p,?_⟩
  simp only [hi]
  simpa only [map_neg] using root_poly (a := a) (U := fun _ => V) hv (-p)

theorem Both.coords (h : Both F) (i : Idx n) :
    ∃ p : MP K n, ∀ y : G, eval (point y.val) p = point (F y).val i := by
  let Q : Fin n × Fin n → MP K n := fun v => X (true,v)
  have he (y : G) : (fun j => eval (point y.val) (Q j)) = PinPeel.coords y := by
    funext j
    rw [show Q j = X (true,j) from rfl,eval_X]
    rfl
  rcases i with ⟨u,i,j⟩
  cases u
  · obtain ⟨P,hP⟩ := h.2 i j
    refine ⟨bind₁ Q P,fun y => ?_⟩
    rw [Orbit4.eval_bind,he]
    exact hP y
  · obtain ⟨P,hP⟩ := h.1 i j
    refine ⟨bind₁ Q P,fun y => ?_⟩
    rw [Orbit4.eval_bind,he]
    exact hP y

theorem paired_word {U : Xr r → K → G}
    (hu : ∀ x, Positive T G x → ∃ (a : Xr r) (V : K → G),
      RootMap T G a (fun t => (V t).val) ∧ ∀ t, (U x t,V t) ∈ J)
    (l : Word K n r) (hl : ∀ z ∈ l, Positive T G z.1) :
    ∃ F : G → G, Both F ∧ ∀ y : G, (evalWord U l y,F y) ∈ J := by
  induction l with
  | nil => exact ⟨fun _ => 1,both_one,fun _ => J.one_mem⟩
  | cons z l ih =>
    obtain ⟨a,V,hV,hJ⟩ := hu z.1 (hl _ List.mem_cons_self)
    obtain ⟨F,hF,hf⟩ := ih (fun t hm => hl t (List.mem_cons_of_mem _ hm))
    refine ⟨_,(both_root hV z.2).mul hF,?_⟩
    intro y
    exact J.mul_mem (hJ (eval (coords y) z.2)) (hf y)

/-- Read the second matrix in a correspondence using polynomial coordinates
of its first matrix when the latter raises heights strictly off the identity. -/
theorem single_read [IsAlgClosed K] (h : Model G w R)
    (ht : ∀ t, (T.t t).val = tor w t) (b : Xr r)
    (hroot : ∀ x, Positive T G x → ∃ (y : Xr r) (U V : K → G),
      RootMap T G x (fun t => (U t).val) ∧ RootMap T G y (fun t => (V t).val) ∧
      ∀ t, (U t,V t) ∈ J)
    (hker : PinGraph.fiber J = ⊥) :
    ∀ i : Idx n, ∃ p : MP K n, ∀ z ∈ J, raises w b z.1 →
      MvPolynomial.eval (point z.1.val) p = point z.2.val i := by
  classical
  have pick (x : Xr r) : ∃ U : K → G, Positive T G x →
      RootMap T G x (fun t => (U t).val) ∧
      ∃ (y : Xr r) (V : K → G), RootMap T G y (fun t => (V t).val) ∧
        ∀ t, (U t,V t) ∈ J := by
    by_cases hx : Positive T G x
    · obtain ⟨y,U,V,hu,hv,hJ⟩ := hroot x hx
      exact ⟨U,fun _ => ⟨hu,y,V,hv,hJ⟩⟩
    exact ⟨fun _ => 1,fun hp => False.elim (hx hp)⟩
  choose U hU using pick
  have hs : supplied T b U := fun x hx _ => (hU x hx).1
  obtain ⟨l,hl,hword⟩ := readout h ht hs
  obtain ⟨F,hF,hf⟩ := paired_word (J := J) (T := T) (U := U)
    (fun x hx => (hU x hx).2) l (fun z hz => (hl z hz).1)
  intro i
  obtain ⟨P,hP⟩ := hF.coords i
  refine ⟨P,?_⟩
  rintro ⟨x,y⟩ hxy hx
  have hh := hf x
  rw [← hword x hx] at hh
  have he : F x = y := PinGraph.single J hker hh hxy
  exact (hP x).trans (congrArg (fun t : G => point t.val i) he)

end
end PinPeel
