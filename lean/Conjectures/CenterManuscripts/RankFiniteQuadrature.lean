import Mathlib
import Conjectures.CenterManuscripts.FieldDescriptionMembership

/-!
A uniform rational quadrature for all integer coefficient lists.
All choices of precision are made by a terminating search through
rational enclosures. We use the verified FieldSysCommon lemmas
for computation on the standard rational encoding.
-/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace RationalMellin
open Computable FieldSysCommon
variable {X Y : Type} [Primcodable X] [Primcodable Y]

lemma findC [Inhabited Y] {p : X → Y → Prop} [DecidableRel p]
    (h : Computable₂ fun x y => decide (p x y)) (he : ∀ x, ∃ y, p x y) :
    ∃ f : X → Y, Computable f ∧ ∀ x, p x (f x) := by
  obtain ⟨f,hf,hs⟩ := FieldSysCommon.search h
  have H (x : X) : ∃ y ∈ f x, p x y := by
    obtain ⟨y,hy,hp⟩ := hs x (by obtain ⟨z,hz⟩ := he x; exact ⟨z,decide_eq_true hz⟩)
    exact ⟨y,hy,of_decide_eq_true hp⟩
  choose u hu hv using H
  exact ⟨u,hf.of_eq_tot hu,hv⟩

lemma intC : Computable (fun z : ℤ => (z:ℚ)) := by
  apply (primrec_mkRatSafe.comp (Primrec.id.pair (Primrec.const 1))).to_comp.of_eq
  intro z
  rw [mkRatSafe_eq_div (by simp)]
  simp

lemma natC : Computable (fun n : ℕ => (n:ℚ)) := by
  exact (intC.comp primrec_int_ofNat.to_comp).of_eq (by intro n; simp)

lemma numC : Computable Rat.num := by
  let p : ℚ → ℤ × ℕ → Prop := fun x u => good u ∧ mkRatSafe u = x
  have ht : PrimrecRel p :=
    (primrec_pos_coprime.comp (primrec_int_natAbs.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).and
      (Primrec.eq.comp (primrec_mkRatSafe.comp Primrec.snd) Primrec.fst)
  classical
  obtain ⟨f,hf,h⟩ := findC (p := p) ht.decide.to_comp
    (fun x => ⟨(x.num,x.den),⟨x.pos,x.reduced⟩,mkRatSafe_rat x⟩)
  apply (fst.comp hf).of_eq
  intro x
  exact (mkRatSafe_num (h x).1).symm.trans (congrArg Rat.num (h x).2)

lemma qneg : Computable (fun q : ℚ => -q) :=
  (qmul.comp (Computable.const (-1)) Computable.id).of_eq (by intro q; simp)

lemma qsub : Computable₂ ((· - ·) : ℚ → ℚ → ℚ) :=
  (qadd.comp fst (qneg.comp snd)).to₂.of_eq (by rintro ⟨a,b⟩; simp [sub_eq_add_neg])

lemma qinv : Computable (fun x : ℚ => x⁻¹) := by
  let p : ℚ → ℚ → Prop := fun x y => if x = 0 then y = 0 else x*y = 1
  have hd : DecidableRel p := fun x y => by unfold p; split <;> infer_instance
  have ht : Computable₂ fun x y => decide (p x y) := by
    apply (Computable.cond (Primrec.eq.decide.to_comp.comp fst (Computable.const 0))
      (Primrec.eq.decide.to_comp.comp snd (Computable.const 0))
      (Primrec.eq.decide.to_comp.comp (qmul.comp fst snd) (Computable.const 1))).to₂.of_eq
    rintro ⟨x,y⟩
    by_cases hx : x = 0 <;> simp [p,hx]
  obtain ⟨f,hf,h⟩ := findC (p := p) ht
    (fun x => ⟨x⁻¹,by unfold p; split <;> simp_all⟩)
  apply hf.of_eq
  intro x
  have hh := h x
  unfold p at hh
  split at hh
  · simp_all
  · exact eq_inv_of_mul_eq_one_right hh

lemma qdiv : Computable₂ ((· / ·) : ℚ → ℚ → ℚ) :=
  (qmul.comp fst (qinv.comp snd)).to₂.of_eq (by rintro ⟨a,b⟩; simp [div_eq_mul_inv])

lemma qle : Computable₂ (fun a b : ℚ => decide (a ≤ b)) := by
  have hp : Primrec (fun z : ℤ => decide (0 ≤ z)) := by
    apply (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2))
      (Primrec.const 0)).of_eq
    intro z
    cases z with
    | ofNat n => simp [int_encode_ofNat,int_encode_natCast]
    | negSucc n => simp [int_encode_negSucc, Nat.add_mod]
  apply (hp.to_comp.comp (numC.comp (qsub.comp snd fst))).to₂.of_eq
  rintro ⟨a,b⟩
  simp [Rat.num_nonneg]

lemma qmax : Computable₂ (fun x y : ℚ => max x y) :=
  (Computable.cond (qle.comp fst snd) snd fst).to₂.of_eq
    (by rintro ⟨a,b⟩;rcases le_total a b with h|h
        · simp [max_eq_right h,h]
        · by_cases he : a = b
          · simp [he]
          · simp [max_eq_left h,not_le.mpr (lt_of_le_of_ne h (Ne.symm he))])

lemma qpow : Computable₂ (fun x : ℚ => fun n : ℕ => x^n) := by
  have h := Computable.nat_rec (α := ℚ × ℕ) (g := fun _ => (1:ℚ)) snd (Computable.const 1)
    (h := fun a (z : ℕ × ℚ) => z.2 * a.1)
    (qmul.comp (snd.comp snd) (fst.comp fst)).to₂
  apply h.to₂.of_eq
  rintro ⟨a,n⟩
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ,ih]

lemma sumC {D : X → ℕ} (hD : Computable D) {f : X × ℕ → ℚ} (hf : Computable f) :
    Computable fun x => ∑ i ∈ Finset.range (D x), f (x,i) := by
  have h := Computable.nat_rec hD (Computable.const (0:ℚ))
    (h := fun x (z : ℕ × ℚ) => z.2 + f (x,z.1))
    (qadd.comp (snd.comp snd) (hf.comp (fst.pair (fst.comp snd)))).to₂
  apply h.of_eq
  intro x
  induction D x with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ,ih]

def Eff (f : X → ℝ) : Prop :=
  ∃ l u : X × ℕ → ℚ, Computable l ∧ Computable u ∧ ∀ x : X,
    (∀ n : ℕ, 0 ≤ (l (x,n):ℝ) ∧ (l (x,n):ℝ) ≤ f x ∧ f x ≤ (u (x,n):ℝ)) ∧
    Tendsto (fun n => (l (x,n):ℝ)) atTop (𝓝 (f x)) ∧
    Tendsto (fun n => (u (x,n):ℝ)) atTop (𝓝 (f x))

namespace Eff
variable {f g : X → ℝ}

lemma nn (h : Eff f) (x : X) : 0 ≤ f x := by
  obtain ⟨l,u,_,_,H⟩ := h
  exact ((H x).1 0).1.trans ((H x).1 0).2.1

lemma comp {y : Y → X} (h : Eff f) (hy : Computable y) : Eff (fun a => f (y a)) := by
  obtain ⟨l,u,cl,cu,H⟩ := h
  exact ⟨_,_,cl.comp ((hy.comp fst).pair snd),cu.comp ((hy.comp fst).pair snd),fun a => H (y a)⟩

lemma rat {v : X → ℚ} (hc : Computable v) (h : ∀ x, 0 ≤ v x) : Eff (fun x => (v x:ℝ)) := by
  exact ⟨_,_,hc.comp fst,hc.comp fst,fun x =>
    ⟨fun _ => ⟨by exact_mod_cast (h x),le_rfl,le_rfl⟩,tendsto_const_nhds,tendsto_const_nhds⟩⟩

lemma nat {v : X → ℕ} (hc : Computable v) : Eff (fun x => (v x:ℝ)) := by
  simpa using rat (natC.comp hc) (by intro x; positivity)

lemma one : Eff (fun _ : X => (1:ℝ)) := by
  simpa using nat (Computable.const (α := X) 1)

lemma add (h : Eff f) (k : Eff g) : Eff (fun x => f x + g x) := by
  obtain ⟨l,u,cl,cu,H⟩ := h
  obtain ⟨r,v,cr,cv,G⟩ := k
  refine ⟨_,_,qadd.comp cl cr, qadd.comp cu cv, fun x => ?_⟩
  simp only [Rat.cast_add]
  refine ⟨fun n => ?_,(H x).2.1.add (G x).2.1,(H x).2.2.add (G x).2.2⟩
  obtain ⟨ha,hb,hc⟩ := (H x).1 n
  obtain ⟨hd,he,hf⟩ := (G x).1 n
  exact ⟨add_nonneg ha hd,add_le_add hb he,add_le_add hc hf⟩

lemma mul (h : Eff f) (k : Eff g) : Eff (fun x => f x * g x) := by
  obtain ⟨l,u,cl,cu,H⟩ := h
  obtain ⟨r,v,cr,cv,G⟩ := k
  refine ⟨_,_,qmul.comp cl cr, qmul.comp cu cv, fun x => ?_⟩
  simp only [Rat.cast_mul]
  refine ⟨fun n => ?_,(H x).2.1.mul (G x).2.1,(H x).2.2.mul (G x).2.2⟩
  obtain ⟨ha,hb,hc⟩ := (H x).1 n
  obtain ⟨hd,he,hf⟩ := (G x).1 n
  exact ⟨mul_nonneg ha hd,mul_le_mul hb he hd (ha.trans hb),
    mul_le_mul hc hf (hd.trans he) (ha.trans (hb.trans hc))⟩

lemma pow {j : X → ℕ} (h : Eff f) (hj : Computable j) : Eff (fun x => f x ^ j x) := by
  obtain ⟨l,u,cl,cu,H⟩ := h
  refine ⟨_,_,qpow.comp cl (hj.comp fst),qpow.comp cu (hj.comp fst),fun x => ?_⟩
  simp only [Rat.cast_pow]
  refine ⟨fun n => ?_,(H x).2.1.pow _,(H x).2.2.pow _⟩
  obtain ⟨ha,hb,hc⟩ := (H x).1 n
  exact ⟨pow_nonneg ha _,pow_le_pow_left₀ ha hb _,pow_le_pow_left₀ (ha.trans hb) hc _⟩

lemma sum {D : X → ℕ} (hD : Computable D) {F : X × ℕ → ℝ} (h : Eff F) :
    Eff (fun x => ∑ i ∈ Finset.range (D x), F (x,i)) := by
  obtain ⟨l,u,cl,cu,H⟩ := h
  have sh : Computable (fun w : (X × ℕ) × ℕ => ((w.1.1,w.2),w.1.2)) :=
    ((fst.comp fst).pair snd).pair (snd.comp fst)
  refine ⟨_,_,sumC (hD.comp fst) (cl.comp sh),sumC (hD.comp fst) (cu.comp sh),fun x => ?_⟩
  simp only [Rat.cast_sum]
  refine ⟨fun n => ?_,tendsto_finsetSum _ (fun i _ => (H (x,i)).2.1),
    tendsto_finsetSum _ (fun i _ => (H (x,i)).2.2)⟩
  exact ⟨Finset.sum_nonneg (fun i _ => ((H (x,i)).1 n).1),
    Finset.sum_le_sum (fun i _ => ((H (x,i)).1 n).2.1),
    Finset.sum_le_sum (fun i _ => ((H (x,i)).1 n).2.2)⟩

/-- The witnesses may encode several precision choices. -/
lemma searchWidth {D : Type} [Primcodable D] [Inhabited D] {lo hi : X × D → ℚ}
    (cl : Computable lo) (cu : Computable hi)
    (gap : ∀ x : X, ∀ e : ℝ, 0 < e → ∃ k, (hi (x,k):ℝ) - (lo (x,k):ℝ) < e)
    {a : X × ℕ → ℚ} (ca : Computable a) (pa : ∀ w, 0 < a w) :
    ∃ s : X × ℕ → D, Computable s ∧ ∀ w,
      (hi (w.1,s w):ℝ) - (lo (w.1,s w):ℝ) ≤ (a w:ℝ) := by
  let test := fun w : X × ℕ => fun k => hi (w.1,k) - lo (w.1,k) ≤ a w
  have cp : Computable₂ (fun w k => decide (test w k)) :=
    (qle.comp (qsub.comp (cu.comp ((fst.comp fst).pair snd)) (cl.comp ((fst.comp fst).pair snd)))
      (ca.comp fst)).to₂
  have he (w : X × ℕ) : ∃ k, test w k := by
    obtain ⟨k,hk⟩ := gap w.1 _ (show 0 < (a w:ℝ) by exact_mod_cast pa w)
    exact ⟨k,by unfold test; exact_mod_cast hk.le⟩
  obtain ⟨s,cs,hs⟩ := findC (p := test) cp he
  exact ⟨s,cs,fun w => by have hw := hs w; unfold test at hw; exact_mod_cast hw⟩

lemma ofGap {D : Type} [Primcodable D] [Inhabited D] {lo hi : X × D → ℚ}
    (cl : Computable lo) (cu : Computable hi)
    (bound : ∀ x k, 0 ≤ (lo (x,k):ℝ) ∧ (lo (x,k):ℝ) ≤ f x ∧ f x ≤ (hi (x,k):ℝ))
    (gap : ∀ x : X, ∀ e : ℝ, 0 < e → ∃ k, (hi (x,k):ℝ) - (lo (x,k):ℝ) < e) :
    Eff f := by
  have ca : Computable (fun w : X × ℕ => (1:ℚ) / (w.2+1)) :=
    qdiv.comp (Computable.const 1) (qadd.comp (natC.comp snd) (Computable.const 1))
  obtain ⟨s,cs,hs⟩ := searchWidth cl cu gap ca (fun w => by positivity)
  have c : Computable (fun w : X × ℕ => (w.1, s w)) := fst.pair cs
  refine ⟨_,_,cl.comp c,cu.comp c,fun x => ⟨fun n => bound x _,?_⟩⟩
  have hw (n : ℕ) : (hi (x,s (x,n)):ℝ) - (lo (x,s (x,n)):ℝ) ≤ 1 / ((n:ℝ)+1) := by
    simpa using hs (x,n)
  have tl : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have tf : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)) := tendsto_const_nhds
  constructor
  · have t := tf.sub tl
    rw [sub_zero] at t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le t tf ?_ (fun n => (bound x _).2.1)
    intro n
    dsimp
    linarith [(bound x (s (x,n))).2.2,hw n]
  · have t := tf.add tl
    rw [add_zero] at t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tf t (fun n => (bound x _).2.2) ?_
    intro n
    dsimp
    linarith [(bound x (s (x,n))).2.1,hw n]

lemma squeeze {L U : X × ℕ → ℝ} (cL : Eff L) (cU : Eff U)
    (bound : ∀ x k, L (x,k) ≤ f x ∧ f x ≤ U (x,k))
    (gap : ∀ x, Tendsto (fun k => U (x,k) - L (x,k)) atTop (𝓝 0)) :
    Eff f := by
  obtain ⟨l,_,cl,_,H⟩ := cL
  obtain ⟨_,u,_,cu,G⟩ := cU
  have c : Computable (fun w : X × ℕ × ℕ => ((w.1,w.2.1),w.2.2)) :=
    (fst.pair (fst.comp snd)).pair (snd.comp snd)
  apply ofGap (cl.comp c) (cu.comp c)
  · rintro x ⟨k,n⟩
    exact ⟨((H (x,k)).1 n).1,((H (x,k)).1 n).2.1.trans (bound x k).1,
      (bound x k).2.trans ((G (x,k)).1 n).2.2⟩
  · intro x e he
    obtain ⟨k,hk⟩ := ((gap x).eventually_lt_const he).exists
    obtain ⟨n,hn⟩ := (((G (x,k)).2.2.sub (H (x,k)).2.1).eventually_lt_const hk).exists
    exact ⟨(k,n),hn⟩

lemma expQ {q : X → ℚ} (cq : Computable q) (hq : ∀ x, 0 ≤ q x) :
    Eff (fun x => Real.exp (-(q x:ℝ))) := by
  let d (w : X × ℕ) := (↑(w.2+1:ℕ):ℚ)
  let a (w : X × ℕ) := q w.1 / d w
  let l (w : X × ℕ) := (max 0 (1-a w))^(w.2+1)
  let u (w : X × ℕ) := ((1+a w)^(w.2+1))⁻¹
  have cs : Computable (fun w : X × ℕ => w.2+1) := Primrec.succ.to_comp.comp snd
  have ca : Computable a := qdiv.comp (cq.comp fst) (natC.comp cs)
  have cl : Computable l := qpow.comp (qmax.comp (Computable.const 0)
    (qsub.comp (Computable.const 1) ca)) cs
  have cu : Computable u :=
    qinv.comp (qpow.comp (qadd.comp (Computable.const 1) ca) cs)
  refine ⟨l,u,cl,cu,fun x => ?_⟩
  have hx : 0 ≤ (q x:ℝ) := by exact_mod_cast hq x
  refine ⟨fun n => ?_,?_,?_⟩
  · unfold l u a d
    simp only [Rat.cast_pow,Rat.cast_max,Rat.cast_zero,Rat.cast_one,Rat.cast_add,Rat.cast_sub,
      Rat.cast_inv,Rat.cast_div,Rat.cast_natCast]
    have h0 : (0:ℝ) < ↑(n+1:ℕ) := by positivity
    refine ⟨by positivity,?_,?_⟩
    · have h : max 0 (1 - (q x:ℝ) / ↑(n+1:ℕ)) ≤ Real.exp (-(q x:ℝ) / ↑(n+1:ℕ)) :=
        max_le (Real.exp_pos _).le (by rw [sub_eq_add_neg,← neg_div,add_comm]; exact Real.add_one_le_exp _)
      apply (pow_le_pow_left₀ (le_max_left _ _) h (n+1)).trans
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ h0.ne']
    · rw [Real.exp_neg]
      rw [← one_div, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have h := Real.add_one_le_exp ((q x:ℝ) / ↑(n+1:ℕ))
      rw [add_comm] at h
      apply (pow_le_pow_left₀ (by positivity) h (n+1)).trans
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ h0.ne']
  · have t := (Real.tendsto_one_add_div_pow_exp (-(q x:ℝ))).comp (tendsto_add_atTop_nat 1)
    apply t.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (q x:ℝ)] with n hn
    dsimp [l,a,d]
    simp only [Rat.cast_pow,Rat.cast_max,Rat.cast_zero,Rat.cast_one,Rat.cast_sub,
      Rat.cast_div,Rat.cast_natCast,Rat.cast_add,Rat.cast_neg,neg_div,sub_eq_add_neg]
    rw [max_eq_right (by rw [← sub_eq_add_neg]; exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by push_cast; linarith)))]
  · have t := (Real.tendsto_one_add_div_pow_exp (q x:ℝ)).comp (tendsto_add_atTop_nat 1)
    change Tendsto _ _ (𝓝 (Real.exp (-(q x:ℝ))))
    rw [Real.exp_neg]
    simpa [u,a,d,Function.comp_def] using t.inv₀ (Real.exp_pos _).ne'

lemma expNeg (h : Eff f) : Eff (fun x => Real.exp (-f x)) := by
  obtain ⟨l,u,cl,cu,H⟩ := h
  have hl (w : X × ℕ) : 0 ≤ l w := by exact_mod_cast ((H w.1).1 w.2).1
  have hu (w : X × ℕ) : 0 ≤ u w := by
    obtain ⟨h1,h2,h3⟩ := (H w.1).1 w.2
    exact_mod_cast h1.trans (h2.trans h3)
  apply squeeze (expQ cu hu) (expQ cl hl)
  · intro x k
    exact ⟨Real.exp_le_exp.mpr (neg_le_neg ((H x).1 k).2.2),
      Real.exp_le_exp.mpr (neg_le_neg ((H x).1 k).2.1)⟩
  · intro x
    simpa only [sub_self] using (H x).2.1.neg.rexp.sub (H x).2.2.neg.rexp

/-- Rational test for a lower or upper bound on the reciprocal square root. -/
lemma invRoot {N : X → ℕ} (cN : Computable N) (hN : ∀ x, 0 < N x) :
    Eff (fun x => (Real.sqrt (N x:ℝ))⁻¹) := by
  let a := fun w : X × ℚ × ℚ => max 0 w.2.1
  let b := fun w : X × ℚ × ℚ => max 0 w.2.2
  let l := fun w : X × ℚ × ℚ => if (N w.1:ℚ) * (a w)^2 ≤ 1 then a w else 0
  let u := fun w : X × ℚ × ℚ => if 1 ≤ (N w.1:ℚ) * (b w)^2 then b w else 1
  have ca : Computable a := qmax.comp (Computable.const _) (fst.comp snd)
  have cb : Computable b := qmax.comp (Computable.const _) (snd.comp snd)
  have cs {f : X × ℚ × ℚ → ℚ} (c : Computable f) :
      Computable (fun w => (N w.1:ℚ) * (f w)^2) :=
    qmul.comp (natC.comp (cN.comp fst)) (qpow.comp c (Computable.const 2))
  have cl : Computable l :=
    (Computable.cond (qle.comp (cs ca) (Computable.const 1)) ca (Computable.const 0)).of_eq
      (by intro w; simp [l, Bool.cond_decide])
  have cu : Computable u :=
    (Computable.cond (qle.comp (Computable.const 1) (cs cb)) cb (Computable.const 1)).of_eq
      (by intro w; simp [u, Bool.cond_decide])
  have eq (x : X) : (N x:ℝ)*((Real.sqrt (N x:ℝ))⁻¹)^2 = 1 := by
    rw [inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀]
    exact_mod_cast (hN x).ne'
  apply ofGap cl cu
  · intro x k
    have hn : (1:ℝ) ≤ N x := by exact_mod_cast hN x
    have hp : 0 < (N x:ℝ) := by linarith
    have hr : 0 < (Real.sqrt (N x:ℝ))⁻¹ := by positivity
    have ha : 0 ≤ (a (x,k):ℝ) := by exact_mod_cast le_max_left (0:ℚ) k.1
    have hb : 0 ≤ (b (x,k):ℝ) := by exact_mod_cast le_max_left (0:ℚ) k.2
    rw [and_assoc.symm]
    constructor
    · unfold l
      split
      · rename_i h
        have hh : (N x:ℝ)*(a (x,k):ℝ)^2 ≤ 1 := by exact_mod_cast h
        have ht := le_of_mul_le_mul_left (hh.trans_eq (eq x).symm) hp
        exact ⟨ha,by nlinarith⟩
      · simp [hr.le]
    · unfold u
      split
      · rename_i h
        have hh : 1 ≤ (N x:ℝ)*(b (x,k):ℝ)^2 := by exact_mod_cast h
        have ht := le_of_mul_le_mul_left ((eq x).trans_le hh) hp
        nlinarith
      · simp only [Rat.cast_one]
        have ht := le_of_mul_le_mul_left ((eq x).trans_le (hn.trans_eq (mul_one (N x:ℝ)).symm)) hp
        nlinarith
  · intro x e he
    have hn : 0 < (N x:ℝ) := by exact_mod_cast hN x
    let z := (Real.sqrt (N x:ℝ))⁻¹
    have hz : 0 < z := by unfold z; positivity
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show max 0 (z-e/2) < z by rw [max_lt_iff]; constructor <;> linarith)
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show z < z+e/2 by linarith)
    have q0 := (le_max_left _ _).trans hq.le
    have q1 := (le_max_right _ _).trans hq.le
    have r0 : 0 ≤ (r:ℝ) := hz.le.trans hr.le
    have hq2 : (N x:ℚ)*q^2 ≤ 1 := by
      exact_mod_cast (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q0 hq'.le 2) hn.le).trans_eq (eq x)
    have hr2 : 1 ≤ (N x:ℚ)*r^2 := by
      exact_mod_cast (eq x).symm.trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hr.le 2) hn.le)
    refine ⟨(q,r),?_⟩
    simp only [u,l,a,b,max_eq_right (show 0 ≤ q by exact_mod_cast q0),
      max_eq_right (show 0 ≤ r by exact_mod_cast r0),if_pos hq2,if_pos hr2]
    linarith

/-- Product of an increasing and a decreasing factor. The difference
of the two rectangle sums is bounded using two telescoping sums. -/
lemma rectangles (f g : ℝ → ℝ)
    (hf : MonotoneOn f (Set.Ici 0)) (hg : AntitoneOn g (Set.Ici 0))
    (pf : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t) (pg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t)
    (hc : ContinuousOn (fun t => f t * g t) (Set.Ici 0))
    (n : ℕ) (a : ℕ → ℝ) (d b : ℝ) (hd : 0 ≤ d)
    (h₀ : a 0 = 0) (hn : a n = b) (ha : ∀ i, a (i+1) = a i + d) :
    let l := d * ∑ i ∈ Finset.range n, f (a i) * g (a (i+1))
    let u := d * ∑ i ∈ Finset.range n, f (a (i+1)) * g (a i)
    (l ≤ (∫ t in (0:ℝ)..b, f t * g t) ∧ (∫ t in (0:ℝ)..b, f t * g t) ≤ u) ∧
      u-l ≤ d * (2 * f b * g 0) := by
  intro l u
  have am : Monotone a := monotone_nat_of_le_succ (fun i => by rw [ha]; linarith)
  have ap (i) : 0 ≤ a i := h₀.symm.trans_le (am (Nat.zero_le i))
  have ai (i) := am (Nat.le_succ i)
  have it (i : ℕ) : IntervalIntegrable (fun t => f t * g t) volume (a i) (a (i+1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (ai i)]
    exact hc.mono fun t h => (ap i).trans h.1
  have eq := intervalIntegral.sum_integral_adjacent_intervals (n := n) (a := a) (fun i _ => it i)
  rw [h₀,hn] at eq
  constructor
  · rw [← eq]
    unfold l u
    rw [Finset.mul_sum,Finset.mul_sum]
    constructor
    · apply Finset.sum_le_sum
      intro i _
      have h := intervalIntegral.integral_mono_on (ai i)
        (intervalIntegrable_const (c := f (a i) * g (a (i+1)))) (it i) (by
          intro t ht
          have pt : 0 ≤ t := (ap i).trans ht.1
          exact mul_le_mul (hf (ap i) pt ht.1) (hg pt (ap _) ht.2) (pg _ (ap _)) (pf _ pt))
      rw [intervalIntegral.integral_const,smul_eq_mul, show a (i+1)-a i = d by rw [ha];ring] at h
      exact h
    · apply Finset.sum_le_sum
      intro i _
      have h := intervalIntegral.integral_mono_on (ai i) (it i)
        (intervalIntegrable_const (c := f (a (i+1)) * g (a i))) (by
          intro t ht
          have pt : 0 ≤ t := (ap i).trans ht.1
          exact mul_le_mul (hf pt (ap _) ht.2) (hg (ap i) pt ht.1) (pg _ pt) (pf _ (ap _)))
      rw [intervalIntegral.integral_const,smul_eq_mul, show a (i+1)-a i = d by rw [ha];ring] at h
      exact h
  · unfold l u
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    apply mul_le_mul_of_nonneg_left _ hd
    calc
      _ ≤ ∑ i ∈ Finset.range n, (g 0 * (f (a (i+1)) - f (a i)) +
            f b * (g (a i)-g (a (i+1)))) := by
        apply Finset.sum_le_sum
        intro i hi
        have le := am (Finset.mem_range.mp hi).le
        rw [hn] at le
        have hg0 : g (a i) ≤ g 0 := hg (Set.mem_Ici.mpr le_rfl) (ap i) (ap i)
        have hfb : f (a i) ≤ f b := hf (ap i) ((ap i).trans le) le
        have h1 := mul_le_mul_of_nonneg_right hg0 (sub_nonneg.mpr (hf (ap i) (ap _) (ai i)))
        have h2 := mul_le_mul_of_nonneg_right hfb (sub_nonneg.mpr (hg (ap i) (ap _) (ai i)))
        linarith
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_range_sub (fun i => f (a i)),Finset.sum_range_sub' (fun i => g (a i)),hn,h₀]
        have hb : 0 ≤ b := hn ▸ ap n
        linarith [mul_nonneg (pg _ le_rfl) (pf _ le_rfl),mul_nonneg (pf _ hb) (pg _ hb)]

set_option maxHeartbeats 650000 in
lemma integrate {b : X → ℚ} (cb : Computable b) (hb : ∀ x, 0 ≤ b x)
    {F G : X → ℝ → ℝ}
    (cF : Eff (fun w : X × ℚ => F w.1 (max 0 (w.2:ℝ))))
    (cG : Eff (fun w : X × ℚ => G w.1 (max 0 (w.2:ℝ))))
    (hf : ∀ x, MonotoneOn (F x) (Set.Ici 0)) (hg : ∀ x, AntitoneOn (G x) (Set.Ici 0))
    (pf : ∀ x t, 0 ≤ t → 0 ≤ F x t) (pg : ∀ x t, 0 ≤ t → 0 ≤ G x t)
    (hc : ∀ x, ContinuousOn (fun t => F x t * G x t) (Set.Ici 0)) :
    Eff (fun x => ∫ t in (0:ℝ)..(b x:ℝ), F x t * G x t) := by
  let D := fun w : X × ℕ => w.2+1
  let d := fun w : X × ℕ => b w.1 / (D w:ℚ)
  let a := fun w : X × ℕ => fun i : ℕ => (i:ℚ) * d w
  have cD : Computable D := Primrec.succ.to_comp.comp snd
  have cd : Computable d := qdiv.comp (cb.comp fst) (natC.comp cD)
  have pd (w) : 0 ≤ d w := div_nonneg (hb _) (by positivity)
  have ca {i : (X × ℕ) × ℕ → ℕ} (ci : Computable i) :
      Computable (fun z => (z.1.1,a z.1 (i z))) :=
    (fst.comp fst).pair (qmul.comp (natC.comp ci) (cd.comp fst))
  have atp (i : (X × ℕ) × ℕ → ℕ) (z) :
      max 0 (a z.1 (i z):ℝ) = (a z.1 (i z):ℝ) := by
    apply max_eq_right
    exact_mod_cast mul_nonneg (Nat.cast_nonneg (i z) (α := ℚ)) (pd z.1)
  have ef {i : (X × ℕ) × ℕ → ℕ} (hi : Computable i) :
      Eff (fun z => F z.1.1 (a z.1 (i z):ℝ)) := by
    simpa only [atp i] using cF.comp (ca hi)
  have eg {i : (X × ℕ) × ℕ → ℕ} (hi : Computable i) :
      Eff (fun z => G z.1.1 (a z.1 (i z):ℝ)) := by
    simpa only [atp i] using cG.comp (ca hi)
  have ci : Computable (fun z : (X × ℕ) × ℕ => z.2+1) := Primrec.succ.to_comp.comp snd
  let L := fun w : X × ℕ => (d w:ℝ) * ∑ i ∈ Finset.range (D w),
    F w.1 (a w i:ℝ) * G w.1 (a w (i+1):ℝ)
  let U := fun w : X × ℕ => (d w:ℝ) * ∑ i ∈ Finset.range (D w),
    F w.1 (a w (i+1):ℝ) * G w.1 (a w i:ℝ)
  have cl : Eff L := (rat cd pd).mul (sum cD ((ef snd).mul (eg ci)))
  have cu : Eff U := (rat cd pd).mul (sum cD ((ef ci).mul (eg snd)))
  have bound (x : X) (k : ℕ) :
      (L (x,k) ≤ (∫ t in (0:ℝ)..(b x:ℝ), F x t * G x t) ∧
        (∫ t in (0:ℝ)..(b x:ℝ), F x t * G x t) ≤ U (x,k)) ∧
        U (x,k) - L (x,k) ≤ (d (x,k):ℝ) * (2 * F x (b x:ℝ) * G x 0) := by
    apply rectangles _ _ (hf x) (hg x) (pf x) (pg x) (hc x) (D (x,k))
      (fun i => (a (x,k) i:ℝ)) (d (x,k):ℝ) (b x:ℝ) (by exact_mod_cast pd (x,k))
    · simp [a]
    · simp [a,d,D]; exact mul_div_cancel₀ _ (by positivity)
    · intro i; simp [a,add_mul]
  apply squeeze cl cu (fun x k => (bound x k).1)
  intro x
  have td : Tendsto (fun k => (d (x,k):ℝ)) atTop (𝓝 0) := by
    simpa [d,D,div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b x:ℝ)
  have te := td.mul_const (2 * F x (b x:ℝ) * G x 0)
  rw [zero_mul] at te
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds te
    (fun k => sub_nonneg.mpr ((bound x k).1.1.trans (bound x k).1.2)) (fun k => (bound x k).2)

set_option maxHeartbeats 450000 in
lemma pi : Eff (fun _ : X => Real.pi) := by
  let r := fun z : X × ℚ => max 0 z.2
  have cr : Computable r := qmax.comp (Computable.const _) snd
  have cg : Eff fun z : X × ℚ => 1 / (1 + (max 0 (z.2:ℝ))^2) := by
    have c : Computable (fun z => (1:ℚ) / (1 + r z^2)) :=
      qdiv.comp (Computable.const 1)
        (qadd.comp (Computable.const 1) (qpow.comp cr (Computable.const 2)))
    simpa [r] using rat c (fun z => by positivity)
  have h := integrate (X := X) (b := fun _ => 1) (Computable.const _) (fun _ => by norm_num)
    (F := fun _ _ => 1) (G := fun _ t => 1 / (1+t^2)) one cg
    (fun _ _ _ _ _ _ => le_rfl) (by
      intro x a ha b hb hab
      exact one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl (pow_le_pow_left₀ ha hab 2)))
    (fun _ _ _ => by norm_num) (fun _ _ _ => by positivity)
    (by
      intro x
      simp only [one_mul]
      exact (continuous_const.div (continuous_const.add (continuous_id.pow 2))
        (fun t => by change 1 + t^2 ≠ (0:ℝ); positivity)).continuousOn)
  have h4 : Eff (fun _ : X => (4:ℝ)) := by simpa using nat (Computable.const (α := X) 4)
  convert h4.mul h using 1
  ext x
  simp only [one_mul,Rat.cast_one,integral_one_div_one_add_sq,Real.arctan_one,Real.arctan_zero]
  ring

set_option maxHeartbeats 450000 in
lemma log1p {q : X → ℚ} (cq : Computable q) (hq : ∀ x, 0 ≤ q x) :
    Eff (fun x => Real.log (1 + (q x:ℝ))) := by
  let r := fun z : X × ℚ => max 0 z.2
  have cr : Computable r := qmax.comp (Computable.const _) snd
  have cg : Eff fun z : X × ℚ => (1 + max 0 (z.2:ℝ))⁻¹ := by
    have c : Computable (fun z => (1 + r z)⁻¹) := qinv.comp (qadd.comp (Computable.const 1) cr)
    simpa [r] using rat c (fun z => by unfold r; positivity)
  have h := integrate cq hq (F := fun _ _ => 1) (G := fun _ t => (1+t)⁻¹) one cg
    (fun _ _ _ _ _ _ => le_rfl) (by
      intro x a ha b hb hab
      change 0 ≤ a at ha
      exact inv_anti₀ (by positivity) (add_le_add le_rfl hab)) (fun _ _ _ => by norm_num)
    (by intro x t ht; positivity)
    (by
      intro x
      simp only [one_mul]
      apply ContinuousOn.inv₀ ((continuous_const.add continuous_id).continuousOn)
      intro t ht
      change 0 ≤ t at ht
      change (1:ℝ) + t ≠ 0
      positivity)
  convert h using 1
  ext x
  have hx : 0 ≤ (q x:ℝ) := by exact_mod_cast hq x
  have hi := intervalIntegral.integral_comp_add_left (a := 0) (b := (q x:ℝ))
    (fun y : ℝ => y⁻¹) 1
  rw [add_zero, integral_inv_of_pos (by norm_num) (by positivity),div_one] at hi
  simpa using hi.symm

def coef (N n : ℕ) := (2 * Real.pi / Real.sqrt (N:ℝ)) * (n:ℝ)
def ker (N j n : ℕ) (t : ℝ) := Real.exp (-coef N n * t) * Real.log t ^ j

lemma coef_nn (N n : ℕ) : 0 ≤ coef N n := by unfold coef; positivity

lemma coefEff {N n : X → ℕ} (cN : Computable N) (hN : ∀ x, 0 < N x)
    (cn : Computable n) : Eff (fun x => coef (N x) (n x)) := by
  have ht : Eff (fun _ : X => (2:ℝ)) := by simpa using nat (Computable.const (α := X) 2)
  simpa only [coef,div_eq_mul_inv] using ((ht.mul pi).mul (invRoot cN hN)).mul (nat cn)

set_option maxHeartbeats 650000 in
lemma moment {N j k n : X → ℕ} (cN : Computable N) (hN : ∀ x, 0 < N x)
    (cj : Computable j) (ck : Computable k) (cn : Computable n) :
    Eff (fun x => ∫ t in (1:ℝ)..(1+(k x:ℝ)), ker (N x) (j x) (n x) t) := by
  let A := fun x => coef (N x) (n x)
  let r := fun z : X × ℚ => max 0 z.2
  have cr : Computable r := qmax.comp (Computable.const _) snd
  have pr : ∀ z, 0 ≤ r z := fun _ => le_max_left _ _
  let F := fun (x : X) (t : ℝ) => Real.log (1+t) ^ j x
  let G := fun (x : X) (t : ℝ) => Real.exp (-(A x*(1+t)))
  have cF : Eff fun w : X × ℚ => F w.1 (max 0 (w.2:ℝ)) := by
    simpa [F,r] using (log1p cr pr).pow (cj.comp fst)
  have cG : Eff fun w : X × ℚ => G w.1 (max 0 (w.2:ℝ)) := by
    have hA : Eff A := coefEff cN hN cn
    simpa only [r,Rat.cast_max,Rat.cast_zero,G] using
      ((hA.comp (y := Prod.fst) fst).mul (one.add (rat cr pr))).expNeg
  have hf (x) : MonotoneOn (F x) (Set.Ici 0) := by
    intro a ha b hb hab
    change 0 ≤ a at ha
    exact pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ 1 + a))
      (Real.log_le_log (by positivity) (add_le_add le_rfl hab)) _
  have hg (x) : AntitoneOn (G x) (Set.Ici 0) := by
    intro a ha b hb hab
    exact Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hab) (coef_nn _ _)))
  have pf (x : X) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ F x t :=
    pow_nonneg (Real.log_nonneg (by linarith)) _
  have pg (x : X) (t : ℝ) (_ht : 0 ≤ t) : 0 ≤ G x t := (Real.exp_pos _).le
  have hc (x) : ContinuousOn (fun t => F x t * G x t) (Set.Ici 0) := by
    have hs : Continuous (fun t : ℝ => 1+t) := continuous_const.add continuous_id
    have hlog := hs.continuousOn.log (s := Set.Ici 0)
      (fun t ht => by change 0 ≤ t at ht; change (1:ℝ) + t ≠ 0; positivity)
    exact (hlog.pow _).mul ((continuous_const.mul hs).neg.rexp.continuousOn)
  have h := integrate (natC.comp ck) (by intro x; positivity) cF cG hf hg pf pg hc
  convert h using 1
  ext x
  rw [Rat.cast_natCast]
  simpa only [add_zero,ker,G,F,A,neg_mul,mul_neg,mul_comm] using
    (intervalIntegral.integral_comp_add_left (a := 0) (b := (k x:ℝ))
      (ker (N x) (j x) (n x)) 1).symm

end Eff

/-- Signed output. The positive and negative accumulators need not
be small, only the common rational enclosure has to be narrow. -/
lemma approximate {f g : X → ℝ} (hf : Eff f) (hg : Eff g) :
    ∃ Q : X × ℕ → ℚ, Computable Q ∧
      ∀ x s, |(Q (x,s):ℝ) - (f x - g x)| ≤ (1/2:ℝ)^s := by
  obtain ⟨l,u,cl,cu,H⟩ := hf
  obtain ⟨r,v,cr,cv,G⟩ := hg
  let lo := fun z => l z - v z
  let hi := fun z => u z - r z
  have gap (x : X) (e : ℝ) (he : 0 < e) : ∃ k, (hi (x,k):ℝ) - (lo (x,k):ℝ) < e := by
    have t := ((H x).2.2.sub (G x).2.1).sub ((H x).2.1.sub (G x).2.2)
    rw [sub_self] at t
    simpa only [lo,hi,Rat.cast_sub] using (t.eventually_lt_const he).exists
  have ca : Computable (fun z : X × ℕ => (1/2:ℚ)^z.2) := qpow.comp (Computable.const _) snd
  obtain ⟨s,cs,hs⟩ := Eff.searchWidth (lo := lo) (hi := hi)
    (qsub.comp cl cv) (qsub.comp cu cr) gap ca (fun _ => by positivity)
  refine ⟨_,(qsub.comp cl cv).comp (fst.pair cs),fun x k => ?_⟩
  have hw := hs (x,k)
  simp only [lo,hi,Rat.cast_sub,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hw ⊢
  obtain ⟨_,h₁,h₂⟩ := (H x).1 (s (x,k))
  obtain ⟨_,h₃,h₄⟩ := (G x).1 (s (x,k))
  rw [abs_of_nonpos (by linarith)]
  linarith

abbrev Data := ℕ × ℕ × List ℤ
def len (x : Data) := x.2.2.length
def c (z : Data × ℕ) : ℚ := z.1.2.2.getD z.2 (0:ℤ)
def m (z : Data × ℕ) : ℝ :=
  ∫ t in (1:ℝ)..(1+((len z.1).pred:ℝ)), Eff.ker (z.1.1.pred+1) z.1.2.1 (z.2+1) t

lemma moments : Eff m := by
  have hN : Computable (fun z : Data × ℕ => z.1.1.pred + 1) :=
    Primrec.succ.to_comp.comp (Primrec.pred.to_comp.comp (fst.comp fst))
  have hj : Computable (fun z : Data × ℕ => z.1.2.1) := fst.comp (snd.comp fst)
  have hk : Computable (fun z : Data × ℕ => (len z.1).pred) :=
    Primrec.pred.to_comp.comp (list_length.comp (snd.comp (snd.comp fst)))
  have hi : Computable (fun z : Data × ℕ => z.2+1) := Primrec.succ.to_comp.comp snd
  exact Eff.moment hN (fun _ => Nat.succ_pos _) hj hk hi

def total (x : Data) := ∑ i ∈ Finset.range (len x), (c (x,i):ℝ) * m (x,i)

lemma dataApprox :
    ∃ Q : Data × ℕ → ℚ, Computable Q ∧
      ∀ x s, |(Q (x,s):ℝ) - total x| ≤ (1/2:ℝ)^s := by
  have cc : Computable c :=
    intC.comp ((Primrec.list_getD (0:ℤ)).to_comp.comp (snd.comp (snd.comp fst)) snd)
  have cl : Computable len := list_length.comp (snd.comp snd)
  have hp := Eff.rat (qmax.comp (Computable.const 0) cc) (fun z => le_max_left _ _)
  have hn := Eff.rat (qmax.comp (Computable.const 0) (qneg.comp cc)) (fun z => le_max_left _ _)
  obtain ⟨Q,cQ,h⟩ := approximate (Eff.sum cl (hp.mul moments)) (Eff.sum cl (hn.mul moments))
  refine ⟨Q,cQ,fun x s => ?_⟩
  have a := h x s
  rw [← Finset.sum_sub_distrib] at a
  convert a using 3
  unfold total
  apply Finset.sum_congr rfl
  intro i _
  rw [← sub_mul,Rat.cast_max,Rat.cast_zero,Rat.cast_max,Rat.cast_zero,Rat.cast_neg]
  rcases le_total 0 (c (x,i):ℝ) with hi|hi
  · rw [max_eq_right hi,max_eq_left (neg_nonpos.mpr hi),sub_zero]
  · rw [max_eq_left hi,max_eq_right (neg_nonneg.mpr hi),zero_sub,neg_neg]

lemma table_eq (N j : ℕ) (l : List ℤ) (hN : 0 < N) (hl : 2 ≤ l.length) :
    total (N,j,l) = ∫ t in (1:ℝ)..(l.length:ℝ),
      (∑ i ∈ Finset.range l.length, ((l[i]?.getD 0:ℤ):ℝ) *
        Real.exp (-(2 * Real.pi / Real.sqrt (N:ℝ)) * (↑(i+1:ℕ):ℝ) * t)) * Real.log t^j := by
  let W := fun (i : ℕ) (t : ℝ) => ((l[i]?.getD 0:ℤ):ℝ) * Eff.ker N j (i+1) t
  have hb : (1:ℝ) ≤ l.length := by exact_mod_cast (show 1 ≤ l.length by omega)
  have hi (i : ℕ) : IntervalIntegrable (W i) volume 1 (l.length:ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hb]
    have hlog : ContinuousOn Real.log (Set.Icc (1:ℝ) l.length) := by
      apply Real.continuousOn_log.mono
      intro t ht
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
    exact continuousOn_const.mul
      (((continuous_const.mul continuous_id).rexp.continuousOn).mul (hlog.pow j))
  calc
    _ = ∑ i ∈ Finset.range l.length, ∫ t in (1:ℝ)..(l.length:ℝ), W i t := by
      apply Finset.sum_congr rfl
      intro i _
      change (c ((N,j,l),i):ℝ) * m ((N,j,l),i) = _
      have hh : 1 + ((l.length.pred):ℝ) = (l.length:ℝ) := by
        exact_mod_cast (show 1 + l.length.pred = l.length by rw [Nat.pred_eq_sub_one]; omega)
      simp only [c,m,len,W,List.getD_eq_getElem?_getD,Rat.cast_intCast,hh,
        show N.pred + 1 = N from Nat.succ_pred_eq_of_pos hN,intervalIntegral.integral_const_mul]
    _ = _ := by
      rw [← intervalIntegral.integral_finsetSum (fun i _ => hi i)]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [W,Eff.ker,Eff.coef]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by simp only [neg_mul,mul_assoc]

end RationalMellin
end

open RationalMellin Computable in
theorem Conjectures.CenterManuscripts.RankFiniteQuadrature : (by
  classical
  exact let v := fun (N n : ℕ) (t : ℝ) => Real.exp (-(2 * Real.pi / Real.sqrt (N : ℝ)) * (n : ℝ) * t); let J := fun (N j K : ℕ) (b : ℕ → ℤ) => ∫ t in (1 : ℝ)..(K : ℝ), (∑ n ∈ Finset.range K, (b (n+1) : ℝ) * v N (n+1) t) * Real.log t ^ j; ∃ Q : ℕ × ℕ × List ℤ × ℕ → ℚ, Computable Q ∧ ∀ (N j : ℕ) (l : List ℤ) (s : ℕ), 0 < N → 2 ≤ l.length → |(Q (N,j,l,s) : ℝ) - J N j l.length (fun n => l[n-1]?.getD 0)| ≤ (1/2 : ℝ)^s) := by
  classical
  intro v J
  obtain ⟨u,cu,h⟩ := dataApprox
  let args := fun z : ℕ × ℕ × List ℤ × ℕ => ((z.1,z.2.1,z.2.2.1),z.2.2.2)
  have ca : Computable args :=
    (fst.pair ((fst.comp snd).pair (fst.comp (snd.comp snd)))).pair (snd.comp (snd.comp snd))
  refine ⟨_,cu.comp ca,?_⟩
  intro N j l s hn hl
  have ht := h (N,j,l) s
  rw [table_eq N j l hn hl] at ht
  simpa only [args,J,v,Nat.add_sub_cancel] using ht
