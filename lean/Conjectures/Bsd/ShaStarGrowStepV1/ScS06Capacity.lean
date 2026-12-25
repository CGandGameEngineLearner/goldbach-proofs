import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.ScC02QPrice
import Conjectures.Bsd.ShaStarGrowStepV1.ScC06bCompactDet
import Conjectures.Bsd.ShaStarGrowStepV1.ScS05Screen
import Conjectures.Bsd.ShaStarGrowStepV1.ScS06aExtract

noncomputable section

namespace Conjectures.Bsd.SgCapacityScreenV1.Cap

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaStarGrowV1
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis
open Conjectures.Bsd.SgCapacityScreenV1
open Conjectures.Bsd.SgCapacityScreenV1.P
open Conjectures.Bsd.SgCapacityScreenV1.Screen
open Filter Topology
open scoped Classical

-- === EllipticRank/Star/CV.lean ===





variable {S I A D : Type}

abbrev cvLay (f : I → S) (s : S) (A D : Type) :=
  (Layout.shared f A).prod (Layout.atom s D)

def cv (I : Type) [Nonempty I] (v : A → D → ℚ) (p : (I → A) × D) : ℚ :=
  shared I A ℚ p.1 * v (p.1 Classical.ofNonempty) p.2

theorem cv_eq [Nonempty I] (v : A → D → ℚ) (p : (I → A) × D) (i : I) :
    cv I v p = shared I A ℚ p.1 * v (p.1 i) p.2 := by
  unfold cv shared
  split
  · rename_i h
    rw [h Classical.ofNonempty i]
  · simp



-- === EllipticRank/Star/Capacity/Cone.lean ===




namespace Capacity
open scoped Classical

variable {S T I X : Type}

abbrev lot [Finite X] (L : Layout S X) (t : X → ℚ) := (Raw.of L t).obj

inductive Split : Obj ℚ S → Obj ℚ S → Obj ℚ S → Prop
| atSum {X : Type} [Finite X] (L : Layout S X) (a b : X → ℚ) :
    Split (lot L (a+b)) (lot L a) (lot L b)

theorem Split.mul {x y z : Obj ℚ S} (h : Split x y z) (w : Obj ℚ S) :
    Split (x*w) (y*w) (z*w) := by
  obtain ⟨R,rfl⟩ := w.exists_rep
  cases h with
  | atSum L a b =>
    change Split (lot (L.prod R.lay) (tmul (a+b) R.val)) _ _
    rw [show tmul (a+b) R.val = tmul a R.val + tmul b R.val by ext; exact add_mul ..]
    exact .atSum _ _ _

theorem Split.thru (f : T → S) {x y z : Obj ℚ S} {a : Obj ℚ T}
    (h : Split x y z) (r : x.Res (Obj.map f a)) :
    ∃ b c, Split a b c ∧ y.Res (Obj.map f b) ∧ z.Res (Obj.map f c) := by
  obtain ⟨R,rfl⟩ := a.exists_rep
  cases h with
  | @atSum X _ L t u =>
    let := Fintype.ofFinite X
    rw [← Raw.map_obj, Obj.res_obj, Layout.res_iff] at r
    obtain ⟨k,hk,g⟩ := r
    let p (t : X → ℚ) (i : R.X) := ∑ x, t x * k (x,i)
    have e : R.val = p t + p u := by
      ext i
      simpa only [p, Pi.add_apply, add_mul, Finset.sum_add_distrib] using
        (g i : R.val i = ∑ x, (t + u) x * k (x,i))
    refine ⟨lot R.lay (p t), lot R.lay (p u), ?_, Layout.res_kernel t hk, Layout.res_kernel u hk⟩
    change Split (lot R.lay R.val) _ _
    rw [e]; exact .atSum _ _ _

structure Spot (S : Type) where
  q : Obj ℚ S →* ℝ
  nonneg : ∀ x, 0 ≤ q x
  zero : q 0 = 0
  res {x y} : x.Res y → q y ≤ q x
  K : ℝ
  hp : 0 < K
  triangle {x y z} : Split x y z → q x ≤ K * q y + K * q z

theorem Spot.pos (p : Spot S) {x : Obj ℚ S} (h : x ≠ 0) : 0 < p.q x :=
  lt_of_lt_of_le (by simp) (p.res (.one h))

variable {p : Spot S} {f : S → T}

structure Offers (p : Spot S) (f : S → T) where
  cheap : Obj ℚ T → ℝ → Prop
  pos {x a} : cheap x a → 0 < a
  mul {x y a b} : cheap x a → cheap y b → cheap (x*y) (a*b)
  old {x} : x ≠ 0 → cheap (Obj.map f x) (p.q x)
  sound {x a y} : cheap x a → x.Res (Obj.map f y) → p.q y ≤ a

namespace Offers
variable (o : Offers p f) {x y z : Obj ℚ T} {a b : ℝ}

lemma one : o.cheap 1 1 := by simpa using o.old (x := 1) one_ne_zero

def Top (x : Obj ℚ T) (a : ℝ) : Prop :=
  ∀ {z b w}, o.cheap z b → (x*z).Res (Obj.map f w) → p.q w ≤ a*b

lemma top_nonneg (h : o.Top x a) : 0 ≤ a := by
  simpa [p.zero] using h (w := 0) o.one (by rw [map_zero]; exact .zero _)

lemma top_one : o.Top 1 1 := fun h r => by
  rw [one_mul] at r ⊢
  exact o.sound h r

lemma top_res (h : x.Res y) (g : o.Top x a) : o.Top y a :=
  fun c r => g c ((h.mul (.refl _)).trans r)

lemma top_split (h : Split x y z) (hy : o.Top y a) (hz : o.Top z b) :
    o.Top x (p.K * a + p.K * b) := by
  intro w c t hc r
  obtain ⟨_,_,g,ry,rz⟩ := (h.mul w).thru f r
  rw [add_mul, mul_assoc, mul_assoc]
  exact (p.triangle g).trans (add_le_add (mul_le_mul_of_nonneg_left (hy hc ry) p.hp.le)
    (mul_le_mul_of_nonneg_left (hz hc rz) p.hp.le))

private def Bounded (x : Obj ℚ T) : Prop :=
  ∃ c : ℝ, ∀ {y a}, o.Top y a → o.Top (x*y) (c*a)

private lemma bounded_res (h : (1 : Obj ℚ T).Res x) : o.Bounded x :=
  ⟨1, fun g => o.top_res (h.mul (.refl _)) (by simpa)⟩

private lemma bounded_split (h : Split x y z) (hy : o.Bounded y) (hz : o.Bounded z) :
    o.Bounded x := by
  obtain ⟨a,ha⟩ := hy
  obtain ⟨b,hb⟩ := hz
  refine ⟨p.K * a + p.K * b, fun g => ?_⟩
  rw [add_mul, mul_assoc, mul_assoc]
  exact o.top_split (h.mul _) (ha g) (hb g)

private lemma bounded (x : Obj ℚ T) : o.Bounded x := by
  obtain ⟨@⟨X, fin, L, t⟩, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite X
  change o.Bounded (lot L t)
  rw [← Finset.univ_sum_single t]
  induction (Finset.univ : Finset X) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, show lot L 0 = 0 from Raw.obj_zero.mpr rfl]
    exact o.bounded_res (.zero _)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine o.bounded_split (.atSum ..) (o.bounded_res (.pure one_ne_zero ?_)) ih
    change L.Pure (Pi.single i (t i))
    rw [show Pi.single i (t i) = fun j => (if j = i then 1 else 0) * t i by
      funext j; by_cases e : j = i <;> simp [e]]
    exact (Layout.pure_eq L.local_id (L.local_const L i)).mul (L.pure_const _)

def g (x : Obj ℚ T) := sInf {a | o.Top x a}

lemma g_le (h : o.Top x a) : o.g x ≤ a :=
  csInf_le ⟨0, fun _ => o.top_nonneg⟩ h

lemma g_top (x) : o.Top x (o.g x) := by
  obtain ⟨a,h⟩ := o.bounded x
  have ha : o.Top x a := by rw [← mul_one x, ← mul_one a]; exact h o.top_one
  intro _ _ _ c r
  apply (div_le_iff₀ (o.pos c)).mp
  exact le_csInf ⟨a,ha⟩ (fun _ hb => (div_le_iff₀ (o.pos c)).mpr (hb c r))

lemma g_one : o.g 1 = 1 := by
  refine le_antisymm (o.g_le o.top_one) ?_
  have h1 := o.g_top 1 (w := 1) o.one (by rw [map_one, mul_one]; exact .refl _)
  rw [show p.q 1 = 1 from map_one p.q, mul_one] at h1
  exact h1

lemma g_zero : o.g 0 ≤ 0 := by
  apply o.g_le
  intro z b w _ r
  have : Obj.map f w = 0 := of_not_not fun h => (r.ne h) (zero_mul _)
  rw [Obj.map_eq_zero] at this
  rw [this,p.zero,zero_mul]

lemma g_cheap (c : o.cheap x a) (t) : o.g (x*t) ≤ a * o.g t := by
  apply o.g_le
  intro z b w bz r
  rw [mul_comm x, mul_assoc] at r
  rw [mul_comm a, mul_assoc]
  exact o.g_top t (o.mul c bz) r

lemma g_old {x : Obj ℚ S} (hx : x ≠ 0) (t) :
    p.q x * o.g t ≤ o.g (Obj.map f x * t) := by
  rw [mul_comm, ← le_div_iff₀ (p.pos hx)]
  apply o.g_le
  intro z b w c r
  have g := o.g_top (Obj.map f x * t) (w := x*w) c
    (by rw [map_mul, mul_assoc]; exact (.mul (.refl _) r))
  rw [map_mul] at g
  rw [div_mul_eq_mul_div, le_div_iff₀ (p.pos hx), mul_comm (p.q w)]
  exact g

open Envelope

theorem extend : ∃ r : Spot T,
    (∀ x, r.q (Obj.map f x) = p.q x) ∧ ∀ x a, o.cheap x a → r.q x ≤ a := by
  have gn x := o.top_nonneg (o.g_top x)
  obtain ⟨q,hq,-⟩ := OrbitCone.extract gn o.g_one (fun x =>
    (o.bounded x).imp (fun _ h t => o.g_le (h (o.g_top t)))) 1
  have zero : q 0 = 0 := by
    refine le_antisymm (hq.bound (map_one q) ?_) (hq.nonneg gn _)
    simp only [zero_mul]; exact fun _ => o.g_zero
  have cheap x a (c : o.cheap x a) : q x ≤ a :=
    hq.bound (map_one q) (o.g_cheap c)
  have old x : q (Obj.map f x) = p.q x := by
    by_cases h : x = 0
    · simp [h,p.zero,zero]
    refine le_antisymm (cheap _ _ (o.old h)) ?_
    rw [← one_mul (q _), ← mul_one (p.q _)]
    nth_rw 1 [← map_one q]
    exact hq.coeff_le (by simp only [one_mul]; exact o.g_old h)
  refine ⟨⟨q,hq.nonneg gn,zero,?_,p.K,p.hp,?_⟩,old,cheap⟩
  · intro x y r
    exact hq.le fun _ => o.g_le (o.top_res (r.mul (.refl _)) (o.g_top _))
  · intro x y z s
    simpa using hq 1 (fun _ : Bool => p.K) x (fun b => if b then y else z) (by
      intro t
      simpa using o.g_le (o.top_split (s.mul t) (o.g_top _) (o.g_top _)))

end Offers
end Capacity


-- === EllipticRank/Star/Capacity/Contract.lean ===




namespace Capacity
open scoped Classical

variable {K : Type} [Field K]

section Generic

variable {I A X Y : Type} (L : Layout I X) (M : Layout I Y)

lemma splitPure {k : ((A × X) × Y) → K}
    (hk : (((Layout.atom none A).prod (L.map some)).prod (M.map some)).Pure k) :
    ∃ (u : A → K) (w : X × Y → K),
      (L.prod M).Pure w ∧ ∀ a x y, k ((a, x), y) = u a * w (x, y) := by
  rcases isEmpty_or_nonempty ((A × X) × Y) with h | ⟨⟨⟨a₀, x₀⟩, y₀⟩⟩
  · exact ⟨0, 0, (L.prod M).pure_const 0, fun a x y => isEmptyElim ((a, x), y)⟩
  obtain ⟨s, c, f, hf, hk⟩ := hk
  have piece (i : Option I) : ∃ (u : A → K) (w : X × Y → K),
      (L.prod M).Pure w ∧ ∀ a x y, f i ((a, x), y) = u a * w (x, y) := by
    cases i with
    | none =>
      refine ⟨fun a => f none ((a, x₀), y₀), _, (L.prod M).pure_const 1, fun a x y => ?_⟩
      rw [mul_one]
      exact hf _ _ _ (by simp)
    | some i =>
      refine ⟨fun _ => 1, fun z => f (some i) ((a₀, z.1), z.2), ?_, ?_⟩
      · apply Layout.At.pure (s := i)
        intro z z' h
        apply hf
        simpa using h
      · intro a x y
        rw [one_mul]
        exact hf _ _ _ (by simp)
  choose u w hw eq using piece
  refine ⟨fun a => c * ∏ i ∈ s, u i a, _, Layout.pure_prod (s := s) (fun i _ => hw i), ?_⟩
  intro a x y
  dsimp only
  rw [hk]
  simp_rw [eq, Finset.prod_mul_distrib, ← mul_assoc]

lemma contractRes [Fintype A] [Finite X] {T : A × X → K} {U : Y → K}
    (h : ((Layout.atom none A).prod (L.map some)).Res T (M.map some) U) :
    ∃ u : A → K, L.Res (fun x => ∑ a, T (a, x) * u a) M U := by
  let := Fintype.ofFinite X
  obtain ⟨k, hk, e⟩ := (Layout.res_iff ..).mp h
  obtain ⟨u, w, hw, hk⟩ := splitPure L M hk
  refine ⟨u, (Layout.res_iff ..).mpr ⟨w, hw, fun y => ?_⟩⟩
  rw [e, Fintype.sum_prod_type_right]
  simp_rw [hk, Finset.sum_mul, mul_assoc]

end Generic

section Controlled

variable {I S : Type} (f : I → S) (tip : S) (m d : Type)

def exposeEquiv (X : Type) :
    ((X × (Option I → m)) × (d × d)) ≃
    (m × d) × (X × ((I → m) × d)) where
  toFun
  | ((x, f), (k, j)) => ((f none, k), (x, (f ∘ some, j)))
  invFun
  | ((c, k), (x, (g, j))) => ((x, Option.elim' c g), (k, j))
  left_inv := by
    rintro ⟨⟨x, f⟩, k, j⟩
    exact Prod.ext (Prod.ext rfl (funext (by rintro (_ | _) <;> rfl))) rfl
  right_inv := fun _ => rfl

variable [Fintype I]

abbrev supply [Finite m] [Finite d] (R : Raw K S) : Raw K (Option S) :=
  Raw.of
    ((Layout.atom none (m × d)).prod ((R.lay.prod (cvLay f tip m d)).map some))
    (fun ((c, k), (x, (g, j))) => if g = (fun _ => c) ∧ k = j then R.val x else 0)

lemma supply_eq [Finite m] [Finite d] (R : Raw K S) :
    Obj.map some R.obj *
        (Raw.label K (Option.map f) m).obj *
        (Raw.edge K none (some tip) d).obj =
      (supply f tip m d R).obj := by
  rw [← Raw.map_obj, ← Raw.prod_obj, ← Raw.prod_obj]
  apply Raw.obj_eq.mpr
  refine .inl ⟨exposeEquiv (I := I) m d R.X, ?_, ?_⟩
  · rintro i ⟨⟨x, f⟩, k, j⟩ ⟨⟨x', f'⟩, k', j'⟩ h
    refine ⟨fun e => Prod.ext (h.1.2 none e) (h.2.1 e), fun a ea => ?_⟩
    refine ⟨h.1.1 a ea, fun s es => h.1.2 (some s) ?_, fun e => h.2.2 ?_⟩
    · exact ea.symm.trans (congrArg some es)
    · exact ea.symm.trans (congrArg some e)
  · rintro ⟨⟨x, f⟩, k, j⟩
    change R.val x * shared _ m K f * wire d K (k, j) =
      if f ∘ some = (fun _ => f none) ∧ k = j then R.val x else 0
    have h : (∀ a b, f a = f b) ↔ f ∘ some = (fun _ => f none) := by
      constructor
      · exact fun hf => funext fun s => hf _ _
      · intro hf
        have eq (a) : f a = f none := by
          cases a with
          | none => rfl
          | some s => exact congrFun hf s
        exact fun a b => (eq a).trans (eq b).symm
    simp only [shared, wire, h, mul_ite, mul_one, mul_zero, ← ite_and]
    exact if_congr and_comm rfl rfl

lemma cv_sum [Nonempty I] [Fintype m] (v : m → d → ℚ) :
    cv I v = (fun (g,j) => ∑ c, if g = (fun _ => c) then v c j else 0) := by
  funext ⟨g,j⟩
  rw [cv_eq _ _ (Classical.ofNonempty : I)]
  unfold shared
  dsimp only
  rw [Fintype.sum_eq_single (g (Classical.ofNonempty : I))]
  · simp only [ite_mul, one_mul, zero_mul]
    exact if_congr ⟨fun h => funext fun _ => h ..,
      fun h i k => (congrFun h i).trans (congrFun h k).symm⟩ rfl rfl
  · intro c hc
    exact ite_eq_right (fun h => hc (congrFun h _).symm)

theorem contract [Nonempty I] [Fintype m] [Fintype d] {r x : Obj ℚ S}
    (h : (Obj.map some r *
        (Raw.label ℚ (Option.map f) m).obj *
        (Raw.edge ℚ none (some tip) d).obj).Res (Obj.map some x)) :
    ∃ v : m → d → ℚ, (r * (Raw.of (cvLay f tip m d) (cv I v)).obj).Res x := by
  obtain ⟨R, rfl⟩ := r.exists_rep
  obtain ⟨X, rfl⟩ := x.exists_rep
  rw [supply_eq, ← Raw.map_obj, Obj.res_obj] at h
  obtain ⟨u, hu⟩ := contractRes (R.lay.prod (cvLay f tip m d)) X.lay h
  refine ⟨fun c j => u (c, j), ?_⟩
  rw [cv_sum]
  change (R.lay.prod (cvLay f tip m d)).Res
    (fun (x, (g, j)) => R.val x * ∑ c, if g = (fun _ => c) then u (c, j) else 0) X.lay X.val
  convert! hu using 1
  funext ⟨x, g, j⟩
  dsimp only
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change R.val x * (if g = (fun _ => c) then u (c, j) else 0) =
    ∑ k, (if g = (fun _ => c) ∧ k = j then R.val x else 0) * u (c, k)
  by_cases e : g = (fun _ => c) <;> simp [e, ite_mul]

end Controlled

end Capacity


-- === EllipticRank/Star/Capacity/Spot.lean ===




namespace Capacity
open scoped Classical

variable {S T I X : Type}

abbrev Rate {S : Type} (W : Finset S → ℝ) := OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (trivAV ℚ)

variable {W : Finset S → ℝ} (p : Rate W)

def currency (x : Obj ℚ S) : ℝ :=
  Quotient.lift (fun r : Raw ℚ S => expBot (p.val r.lay r.val)) (by
    intro x y h
    change x.Rel y at h
    exact congrArg _ (le_antisymm (fp_val_le_of_res p.toFlexPrice h.symm.res) (fp_val_le_of_res p.toFlexPrice h.res))) x

def funds : Obj ℚ S →* ℝ where
  toFun := currency p
  map_one' := by
    change expBot (p.val (.subsingle _ Unit) (fun _ => 1)) = _
    rw [fp_val_one p.toFlexPrice, expBot_zero]
  map_mul' x y := by
    obtain ⟨x,rfl⟩ := x.exists_rep
    obtain ⟨y,rfl⟩ := y.exists_rep
    change expBot (p.val (x.lay.prod y.lay) (tmul x.val y.val)) = _
    rw [p.val_tmul, expBot_add]
    rfl

section
variable [Fintype S] [Nonempty S]

def bank : Spot S where
  q := funds p
  nonneg x := by
    obtain ⟨x,rfl⟩ := x.exists_rep
    exact expBot_nonneg _
  zero := expBot_eq_zero.mpr (p.val_eq_bot.mpr rfl)
  res := by
    intro x y h
    obtain ⟨x,rfl⟩ := x.exists_rep
    obtain ⟨y,rfl⟩ := y.exists_rep
    exact expBot_le_expBot.mpr (fp_val_le_of_res p.toFlexPrice h)
  K := Real.exp (W Finset.univ * Real.log 2)
  hp := Real.exp_pos _
  triangle := by
    intro _ _ _ h
    cases h with
    | atSum L a b =>
      refine (expBot_le_expBot.mpr (pr_val_add_le p (L := L) Finset.univ_nonempty (by simp) a b)).trans ?_
      rw [add_comm, expBot_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (expBot_nonneg _)
      rw [expBot_strictMono.monotone.map_max]
      exact max_le (le_add_of_nonneg_right (expBot_nonneg _)) (le_add_of_nonneg_left (expBot_nonneg _))

lemma bank_lot [Finite X] (L : Layout S X) (t : X → ℚ) :
    (bank p).q (lot L t) = expBot (p.val L t) := rfl

end

namespace Spot
variable (s : Spot S)

lemma scalar [Finite X] (L : Layout S X) (t : X → ℚ) (c : ℚ) :
    s.q (lot L (c • t)) ≤ s.q (lot L t) := by
  rw [show c • t = fun i => t i * c by ext; exact mul_comm ..]
  exact s.res (Layout.res_mul t (L.pure_const _))

lemma eq_zero {x} : s.q x = 0 ↔ x = 0 :=
  ⟨fun h => of_not_not fun g => (s.pos g).ne' h, fun h => by rw [h,s.zero]⟩

def generalized : QPrice S (trivAV ℚ) true 1 where
  val L t := logBot (s.q (lot L t))
  val_eq_bot := logBot_eq_bot.trans (s.eq_zero.trans Raw.obj_zero)
  val_tmul L M t u := by
    change logBot (s.q (lot L t * lot M u)) = _
    rw [map_mul, logBot_mul]
  mono_kernel hf _ h :=
    logBot_mono (s.nonneg _) (s.res ((Layout.res_iff ..).mpr ⟨_,hf,h⟩))
  val_smul L c t := by
    by_cases hc : c = 0
    · subst c; simp [show lot L 0 = 0 from Raw.obj_zero.mpr rfl, s.zero]
    have g := s.scalar L (c • t) c⁻¹
    rw [inv_smul_smul₀ hc] at g
    rw [le_antisymm (s.scalar L t c) g]
    simp [trivAV_eq_one hc]
  binary _ _ := by
    refine ⟨Real.log (2*s.K), ?_⟩
    intro X _ L _ a b
    rw [← expBot_le_expBot, expBot_add, expBot_strictMono.monotone.map_max,
      expBot_logBot (s.nonneg _), expBot_logBot (s.nonneg _), expBot_logBot (s.nonneg _),
      expBot_coe, Real.exp_log (mul_pos (by simp) s.hp), mul_comm _ (2*_),
      mul_assoc, two_mul]
    exact (s.triangle (.atSum L a b)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left ..) s.hp.le)
      (mul_le_mul_of_nonneg_left (le_max_right ..) s.hp.le))

def rate : Rate s.generalized.width :=
  s.generalized.toUnitPrice (trivAV_ultra _)

lemma lot_q [Finite X] (L : Layout S X) (t : X → ℚ) :
    s.q (lot L t) = expBot (s.rate.val L t) := (expBot_logBot (s.nonneg _)).symm

end Spot
end Capacity


-- === EllipticRank/Star/Capacity/Sample.lean ===




namespace Capacity
open scoped Classical

variable {S T I X : Type}

variable [Fintype I] [Nonempty I] {W : Finset S → ℝ} {p : Rate W}
variable {f : I → S} {t : S} {N : ℕ} {D : ℝ}

abbrev Bits (n : ℕ) := Fin n → Bool

lemma log_bits (n : ℕ) : Real.log (Nat.card (Bits n)) = n * Real.log 2 := by
  simp [Bits,Nat.card_eq_fintype_card]

private lemma whole_clear {α : Type} [Fintype α] (v : α → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, SgWhole (v i * d) := by
  refine ⟨∏ i : α, (v i).den, Finset.prod_pos fun i _ => (v i).den_pos, fun i => ?_⟩
  refine ⟨(v i).num * ↑(∏ j ∈ Finset.univ.erase i, (v j).den), ?_⟩
  have hprod : (∏ j : α, (v j).den : ℚ) = (v i).den * ∏ j ∈ Finset.univ.erase i, (v j).den := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j : α => ((v j).den : ℚ)) (Finset.mem_univ i)]
    simp [Nat.cast_prod]
  have hnum : v i * (v i).den = (v i).num := by
    have hd : ((v i).den : ℚ) ≠ 0 := by exact_mod_cast (v i).den_pos.ne'
    have := Rat.num_div_den (v i)
    field_simp [hd] at this
    linarith
  rw [Nat.cast_prod, hprod, ← mul_assoc, hnum]
  push_cast
  rfl

def Hit (p : Rate W) (f : I → S) (t : S) (D : ℝ) (N : ℕ) : Prop :=
  ∃ (a b : ℕ), N ≤ b ∧ ∃ v : Bits a → Bits b → ℚ, (∀ i j, SgWhole (v i j)) ∧
    p.val (Layout.shared f (Bits a)) (shared I _ _) + ↑(b * (D * Real.log 2)) <
    p.val (cvLay f t (Bits a) (Bits b)) (cv I v)

lemma hit_pull (g : T → S) (f : I → T) (t : T) :
    Hit (pr_pull p g) f t D N ↔ Hit p (g ∘ f) (g t) D N := by
  simp only [Hit, pr_pull_val, cvLay, Layout.map_prod, Layout.map_atom, Layout.shared,
    Layout.map_pi, Function.comp_apply]

lemma noHit (h : ¬ Hit p f t D N) {a b : ℕ} (hb : N ≤ b) (v : Bits a → Bits b → ℚ) :
    p.val (cvLay f t (Bits a) (Bits b)) (cv I v) ≤
      p.val (Layout.shared f (Bits a)) (shared I _ _) + ↑(b * (D * Real.log 2)) := by
  by_contra! hz
  obtain ⟨d,hd,g⟩ := whole_clear (Function.uncurry v)
  have e : cv I (fun i j => v i j * d) = (d : ℚ) • cv I v := by
    ext; simp [cv]; ring
  apply h
  refine ⟨a,b,hb,_,fun i j => g (i,j), ?_⟩
  simpa only [Function.uncurry, e, p.val_smul, trivAV_eq_one (show (d:ℚ) ≠ 0 by positivity),
    logBot_one, zero_add]

variable [Fintype S] [Nonempty S]

private abbrev label (f : I → S) := (Raw.label ℚ (Option.map f) Bool).obj
private abbrev cable (t : S) := (Raw.edge ℚ none (some t) Bool).obj
private def fee (W : Finset S → ℝ) (f : I → S) := Real.exp (W (Finset.univ.image f) * Real.log 2)
private def toll (D : ℝ) := Real.exp (D * Real.log 2)

private lemma soundLarge (h : ¬ Hit p f t D N) {a b : ℕ} {x y : Obj ℚ S}
    (r : (Obj.map some x * label f ^ a * cable t ^ b).Res (Obj.map some y))
    (hb : N ≤ b) :
    (bank p).q y ≤ (bank p).q x * fee W f ^ a * toll D ^ b := by
  unfold label cable at r
  rw [Raw.label_pow, Raw.edge_pow] at r
  obtain ⟨v,g⟩ := contract _ _ _ _ r
  refine ((bank p).res g).trans ?_
  rw [map_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ((bank p).nonneg _)
  refine (expBot_le_expBot.mpr (noHit h hb v)).trans_eq ?_
  rw [pr_val_shared p, log_bits, expBot_add, expBot_coe, expBot_coe, mul_left_comm,
    Real.exp_nat_mul, Real.exp_nat_mul]
  rfl

private lemma rootTest {x y C : ℝ} (hy : 0 < y)
    (h : ∀ n : ℕ, x^n ≤ y^n * C) : x ≤ y := by
  by_contra! g
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C ((one_lt_div hy).mpr g)
  rw [div_pow, lt_div_iff₀ (pow_pos hy _), mul_comm] at hn
  exact hn.not_ge (h n)

private def shelf (h : ¬ Hit p f t D N) : Offers (bank p) some where
  cheap u c := ∃ x a b, x ≠ 0 ∧ u = Obj.map some x * label f ^ a * cable t ^ b ∧
    c = (bank p).q x * fee W f ^ (a:ℕ) * toll D ^ (b:ℕ)
  pos := by
    rintro _ _ ⟨_,_,_,hx,_,rfl⟩
    have := (bank p).pos hx
    unfold fee toll
    positivity
  old {x} hx := ⟨x,0,0,hx,by simp,by simp⟩
  mul := by
    rintro _ _ _ _ ⟨x,a,b,hx,rfl,rfl⟩ ⟨x',a',b',hx',rfl,rfl⟩
    refine ⟨x*x',a+a',b+b',mul_ne_zero hx hx',?_,?_⟩ <;>
      rw [map_mul,pow_add,pow_add] <;> ac_rfl
  sound := by
    rintro _ _ _ ⟨x,a,b,hx,rfl,rfl⟩ r
    have := (bank p).pos hx
    refine rootTest (C := toll D ^ N) (by unfold fee toll; positivity) (fun n => ?_)
    have h' := (r.pow n).mul (Obj.Res.one (pow_ne_zero N (show cable t ≠ 0 from Raw.edge_ne _ _ _ _)))
    rw [mul_one, mul_pow, mul_pow, ← map_pow, ← map_pow, ← pow_mul, ← pow_mul,
      mul_assoc, ← pow_add] at h'
    have e := soundLarge h h' (Nat.le_add_left ..)
    rw [mul_pow,mul_pow,mul_assoc,←pow_mul,←pow_mul,←pow_add]
    simpa only [map_pow] using e

local instance (priority := high) classicalEq (S : Type) : DecidableEq S := inferInstance

private lemma cap_ext_width {S T K : Type} [Field K] {v : AbsoluteValue K ℝ}
    {W : Finset S → ℝ} {W' : Finset T → ℝ} {q : Price W' v} {f : S → T} {p : Price W v}
    (h : SgPriceExtends q f p) {s : Finset S} (hs : s.Nonempty) :
    W' (s.image f) = W s := by
  have : Nonempty s := hs.to_subtype
  let : Fintype s := Fintype.ofFinite s
  have hh : (pr_pull q f).val (Layout.shared (Subtype.val : s → S) (Fin 2)) (shared s _ _) =
      p.val (Layout.shared (Subtype.val : s → S) (Fin 2)) (shared s _ _) := h _ _
  rw [pr_val_shared, pr_val_shared] at hh
  have himg : Finset.univ.image (Subtype.val : s → S) = s := by ext; simp
  rw [himg] at hh
  have hlog : Real.log (Nat.card (Fin 2)) ≠ 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact (Real.log_pos (by norm_num)).ne'
  exact mul_right_cancel₀ hlog (WithBot.coe_injective (by convert hh))

private lemma cap_ext_d {S T K : Type} [Field K] {v : AbsoluteValue K ℝ}
    {W : Finset S → ℝ} {W' : Finset T → ℝ} {q : Price W' v} {f : S → T} {p : Price W v}
    (h : SgPriceExtends q f p) (a b : S) :
    q.d (f a) (f b) = p.d a b := by
  simpa [OAI.NumberTheory.ExtendedRiemannHypothesis.Price.d] using cap_ext_width h (s := {a, b}) (by simp)

theorem sample (h : ¬ Hit p f t D N) :
    ∃ V, ∃ q : Rate (S := Option S) V, SgPriceExtends q some p ∧
      V (Finset.univ.image (Option.map f)) ≤ W (Finset.univ.image f) ∧
      q.d (some t) none ≤ D := by
  obtain ⟨s,old,cheap⟩ := (shelf h).extend
  have logB : Real.log (Nat.card Bool) = Real.log 2 := by simp
  refine ⟨_, s.rate, ?_, ?_, ?_⟩
  · intro X _ L z
    apply expBot_injective
    rw [← s.lot_q]
    exact old (lot L z)
  · have e := cheap (label f) (fee W f) ⟨1,1,0,one_ne_zero,by simp,by simp⟩
    change s.q (lot _ _) ≤ _ at e
    rw [s.lot_q,pr_val_shared s.rate,logB,expBot_coe,fee,Real.exp_le_exp] at e
    exact le_of_mul_le_mul_right e (Real.log_pos one_lt_two)
  · have e := cheap (cable t) (toll D) ⟨1,0,1,one_ne_zero,by simp,by simp⟩
    have wire_d : s.rate.val (.wire none (some t) Bool) (wire Bool ℚ) =
        ↑(s.rate.d none (some t) * Real.log (Nat.card Bool)) :=
      @pr_val_wire _ _ _ _ _ _ (Classical.decEq _) _ _ _ _ _
    change s.q (lot _ _) ≤ _ at e
    rw [s.lot_q,wire_d,logB,expBot_coe,toll,Real.exp_le_exp] at e
    rw [show s.rate.d (some t) none = s.rate.d none (some t) from pr_d_comm s.rate _ _]
    exact le_of_mul_le_mul_right e (Real.log_pos one_lt_two)

end Capacity


-- === EllipticRank/Star/Capacity/Dual.lean ===




namespace Capacity
open scoped Classical

variable {S T I X : Type}

variable [Fintype I] [Nonempty I] {W : Finset S → ℝ} {p : Rate W}
variable {f : I → S} {t : S} {N : ℕ} {D : ℝ}

open Filter Topology

private theorem trial (h : ¬ Hit p f t D N) (b : Finset S) :
    ∃ V, ∃ q : Rate (S := Option S) V,
      (∀ x ∈ b, ∀ y ∈ b, q.d (some x) (some y) = p.d x y) ∧
      V (insert none (Finset.univ.image (some ∘ f))) ≤ V (Finset.univ.image (some ∘ f)) ∧
      q.d (some t) none ≤ D := by
  let s := insert t (Finset.univ.image f ∪ b)
  let t' : s := ⟨t,Finset.mem_insert_self ..⟩
  let f' (i : I) : s := ⟨f i, Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩
  have : Nonempty s := ⟨t'⟩
  obtain ⟨V,q,e,free,g⟩ := sample
    (mt (hit_pull (Subtype.val : s → S) f' t').mp h)
  obtain ⟨r,hr⟩ := (Subtype.val_injective (p := (· ∈ s))).hasLeftInverse
  refine ⟨_, pr_pull q (Option.map r), ?_, ?_, ?_⟩
  · intro x hx y hy
    have on_b x (hx : x ∈ b) : r x = ⟨x,Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)⟩ :=
      hr ⟨x, _⟩
    rw [show (pr_pull q (Option.map r)).d (some x) (some y) = q.d (Option.map r (some x)) (Option.map r (some y)) from pr_pull_d q _ _ _, Option.map_some, Option.map_some, cap_ext_d e, show (pr_pull p Subtype.val).d (r x) (r y) = p.d (r x).val (r y).val from pr_pull_d p _ _ _, on_b x hx, on_b y hy]
  · have w : (Finset.univ.image (some ∘ f)).image (Option.map r) =
        (Finset.univ.image f').image some := by
      rw [Finset.image_image, Finset.image_image]
      exact congrArg Finset.univ.image (funext fun i => congrArg some (hr (f' i)))
    have lab : insert none ((Finset.univ.image f').image some) = Finset.univ.image (Option.map f') := by
      ext (_|_) <;> simp [Option.exists]
    have h1 : (insert none (Finset.univ.image (some ∘ f))).image (Option.map r) =
        Finset.univ.image (Option.map f') := by
      ext x; cases x with
      | none => simp
      | some a =>
        simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_univ, true_and,
          Function.comp_apply]
        constructor
        · rintro ⟨y, rfl | ⟨i, rfl⟩, hy⟩
          · simp at hy
          · simp only [Option.map_some, Option.some.injEq] at hy
            exact ⟨some i, by simp [Option.map_some, ← hy, f', show r (f i) = f' i from hr (f' i)]⟩
        · rintro ⟨y, hy⟩
          cases y with
          | none => simp at hy
          | some i =>
            simp only [Option.map_some, Option.some.injEq] at hy
            exact ⟨some (f i), Or.inr ⟨i, rfl⟩,
              by simp [Option.map_some, ← hy, f', show r (f i) = f' i from hr (f' i)]⟩
    have h2 : (Finset.univ.image f').image some =
        (Finset.univ.image (some ∘ f)).image (Option.map r) := by
      ext x; cases x with
      | none => simp
      | some a =>
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, hy⟩
          simp only [Option.some.injEq] at hy
          exact ⟨some (f i), ⟨i, rfl⟩,
            by simp [Option.map_some, ← hy, show r (f i) = f' i from hr (f' i)]⟩
        · rintro ⟨_, ⟨i, rfl⟩, hy⟩
          simp only [Option.map_some, Option.some.injEq] at hy
          exact ⟨f' i, ⟨i, rfl⟩,
            by simp [← hy, show r (f i) = f' i from hr (f' i)]⟩
    have hew := cap_ext_width e (Finset.univ_nonempty.image f')
    refine le_trans (le_of_eq (congrArg V (by convert h1))) (free.trans (le_of_eq ?_))
    refine Eq.trans ?_ (congrArg V (by convert h2))
    convert hew.symm using 2
    · exact congrArg (Finset.image Subtype.val) (by ext; simp)
    · convert h2.symm
  · rw [show (pr_pull q (Option.map r)).d (some t) none = q.d (Option.map r (some t)) (Option.map r none) from pr_pull_d q _ _ _, Option.map_some, Option.map_none, show r t = t' from hr t']; exact g

theorem dual (h : ¬ Hit p f t D N) :
    ∃ V, ∃ q : Rate (S := Option S) V,
      (∀ x y, q.d (some x) (some y) = p.d x y) ∧
      V (insert none (Finset.univ.image (some ∘ f))) ≤ V (Finset.univ.image (some ∘ f)) ∧
      q.d (some t) none ≤ D := by
  choose Vs qs eqd free near using trial h
  let u : Ultrafilter (Finset S) := Ultrafilter.of atTop
  have exactd x y : ∀ᶠ b in u, (qs b).d (some x) (some y) = p.d x y :=
    Ultrafilter.of_le atTop (eventually_atTop.mpr ⟨{x,y}, fun b hb =>
      eqd b x (hb (by simp)) y (hb (by simp))⟩)
  have rad (x) : ∃ c, ∀ᶠ b in u, (qs b).d (some t) x ≤ c := by
    cases x with
    | none => exact ⟨_, Eventually.of_forall near⟩
    | some x => exact ⟨_, (exactd t x).mono (fun _ => Eq.le)⟩
  have bdd x y : ∃ c, ∀ᶠ b in u, (qs b).d x y ≤ c := by
    obtain ⟨a,ha⟩ := rad x
    obtain ⟨c,hc⟩ := rad y
    refine ⟨a+c, ?_⟩
    filter_upwards [ha,hc] with b hx hy
    have hx' : (qs b).d x (some t) ≤ a := by
      rw [show (qs b).d x (some t) = (qs b).d (some t) x from pr_d_comm (qs b) x (some t)]
      exact hx
    exact (pr_d_triangle (qs b) x (some t) y).trans (add_le_add hx' hy)
  obtain ⟨V,q,-,dd,ww⟩ := P.compact u qs bdd
  refine ⟨V, q, fun x y => tendsto_nhds_unique_of_eventuallyEq (dd ..) tendsto_const_nhds (exactd x y),
    ?_, le_of_tendsto' (dd ..) near⟩
  exact le_of_tendsto_of_tendsto' (ww _ (Finset.insert_nonempty ..))
    (ww _ (Finset.univ_nonempty.image _)) free

theorem screen [Bose.PgInst] {ι : Type} [Fintype ι] {ρ : ℝ} (hρ : 1 < ρ)
    (hn : Fintype.card I ≤ ρ ^ (Fintype.card ι + 1))
    (g : Screen.Loft ι → S) (he : ∀ x y, p.d (g x) (g y) = dist x y)
    {A : ℝ} (hA : 0 ≤ A)
    (hp : ∀ i, ∃ a ∈ Set.Ioc (0:ℝ) A, Screen.Pillar p.d g (f i) a)
    (far : D + ρ * A < p.d t (g 0)) (N : ℕ) :
    Hit p f t D N := by
  by_contra h
  obtain ⟨_,q,d,free,near⟩ := dual h
  apply far.not_ge
  rw [← d]
  refine (pr_d_triangle q _ none _).trans (add_le_add near ?_)
  rw [pr_d_comm q]
  refine Screen.test hρ hn (by convert free) (fun x => some (g x)) (fun x y => by rw [d, he]) hA (fun i => ?_)
  obtain ⟨a,ha,j,j0,j1,jd⟩ := hp i
  exact ⟨a,ha,fun x t => some (j x t), by simp [j0], congrArg some j1, fun x t y u => by rw [d, jd]⟩

end Capacity


end Conjectures.Bsd.SgCapacityScreenV1.Cap
