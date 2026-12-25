import Conjectures.Bsd.ClosureLowerSweetSpotV1


noncomputable section
open Conjectures.Bsd.SeedC03
open scoped Quaternion
namespace DiagLaw
variable {I J K : Type}
/- Real determinants of involutions have absolute value one. This applies
   to right-left reflection on an arbitrary finite coordinate block. -/
lemma col_mul (M : QMat I I) (N : QMat I I) :
    QMat.colMap (M * N) = (QMat.colMap M).comp (QMat.colMap N) := by
  apply LinearMap.ext
  intro x
  exact QMat.mul_assoc M N x

lemma column (A : HMat I) (M : QMat I J) (x : QCol J) :
    (A.pull M).quad x = A.quad (M * x) := by
  simp only [HMat.quad,HMat.mat_pull,QMat.adj_mul,QMat.mul_assoc]

lemma invPos [Finite I] (A : HMat I) (M : QMat I I) (h : M * M = 1) :
    (A.pull M).PosDef ↔ A.PosDef := by
  have inv (x : QCol I) : M * (M * x) = x := by
    rw [← QMat.mul_assoc,h,QMat.one_mul]
  have nz {x : QCol I} (e : x ≠ 0) : M * x ≠ 0 := by
    intro E
    apply e
    calc
      x = M * (M * x) := (inv x).symm
      _ = 0 := by rw [E,QMat.mul_zero]
  constructor
  · intro b x hx
    have g := b (nz hx)
    rwa [column, inv] at g
  · intro b x hx
    rw [column]
    exact b (nz hx)

lemma abs_det_inv [Finite I] (M : QMat I I) (h : M * M = 1) :
    |LinearMap.det (QMat.colMap M)| = 1 := by
  have ho : QMat.colMap (1 : QMat I I) = LinearMap.id := by
    exact LinearMap.ext (fun x => QMat.one_mul x)
  have d := congrArg (fun a : QMat I I => LinearMap.det (QMat.colMap a)) h
  rw [col_mul, LinearMap.det_comp, ho, LinearMap.det_id] at d
  have ht := congrArg Real.sqrt d
  rwa [Real.sqrt_mul_self_eq_abs, Real.sqrt_one] at ht

lemma reflDet [Finite I] (A : HMat I) (M : QMat I I) (h : M * M = 1) :
    (A.pull M).detP = A.detP := by
  classical
  have ha : M.adj * M.adj = 1 := by
    rw [← QMat.adj_mul,h,QMat.adj_one]
  by_cases p : A.PosDef
  · rw [((invPos A M h).mpr p).detP_eq,p.detP_eq]
    unfold HMat.det QMat.gdet
    rw [HMat.mat_pull, col_mul, col_mul, LinearMap.det_comp, LinearMap.det_comp,
      abs_mul,abs_mul,abs_det_inv M h,abs_det_inv M.adj ha,one_mul,mul_one]
  · rw [HMat.detP_of_not_posDef (mt (invPos A M h).mp p),HMat.detP_of_not_posDef p]

/- Splitting off one quaternionic coordinate. -/
structure Splitting (I J : Type) [Finite I] [Finite J] where
  b : QMat J I
  e : QCol I
  bb : b * b.adj = 1
  ee : e.adj * e = 1
  be : b * e = 0
  total : b.adj * b + e * e.adj = 1

namespace Splitting
variable [Finite I] [Finite J] (u : Splitting I J)

lemma eb : u.e.adj * u.b.adj = 0 := by rw [← QMat.adj_mul, u.be,QMat.adj_zero]

lemma left (x : QCol I) : u.b.adj * (u.b * x) + u.e * (u.e.adj * x) = x := by
  rw [← QMat.mul_assoc, ← QMat.mul_assoc, ← QMat.add_mul,u.total,QMat.one_mul]

lemma left_b (x : QCol J) (q : QCol Unit) : u.b * (u.b.adj * x + u.e * q) = x := by
  rw [QMat.mul_add, ← QMat.mul_assoc, ← QMat.mul_assoc, u.bb, u.be,
    QMat.one_mul,QMat.zero_mul, add_zero]

lemma left_e (x : QCol J) (q : QCol Unit) : u.e.adj * (u.b.adj * x + u.e * q) = q := by
  rw [QMat.mul_add, ← QMat.mul_assoc, ← QMat.mul_assoc, u.eb, u.ee,
    QMat.one_mul,QMat.zero_mul, zero_add]

def coords : QCol I ≃ₗ[ℝ] QCol J × QCol Unit where
  toFun x := (u.b * x, u.e.adj * x)
  invFun p := u.b.adj * p.1 + u.e * p.2
  left_inv := u.left
  right_inv p := Prod.ext (u.left_b p.1 p.2) (u.left_e p.1 p.2)
  map_add' _ _ := Prod.ext (QMat.mul_add ..) (QMat.mul_add ..)
  map_smul' _ _ := Prod.ext (QMat.mul_smul ..) (QMat.mul_smul ..)

lemma inject_e : u.e ≠ 0 := by
  intro h
  have v := congrArg (fun x : QMat Unit Unit => x () ()) u.ee
  simp [h,QMat.one_apply] at v

lemma onto {B : HMat J} (p : B.PosDef) (y : QCol J) : ∃ x : QCol J, B.mat * x = y := by
  have h : Function.Injective (QMat.colMap B.mat) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x eq
    by_contra hx
    have f := p hx
    change B.mat * x = 0 at eq
    rw [HMat.quad,QMat.mul_assoc,eq,QMat.mul_zero,QMat.tr_zero] at f
    exact lt_irrefl _ f
  exact LinearMap.injective_iff_surjective.mp h y

def valQ : QCol Unit ≃ₗ[ℝ] ℍ where
  toFun x := x () ()
  invFun q := QMat.scalar q
  left_inv x := by apply QMat.ext; rintro ⟨⟩ ⟨⟩; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma tr_sq (q : QCol Unit) : (q.adj * q).tr = Quaternion.normSq (valQ q) := by
  rw [QMat.tr_fintype]
  simp [QMat.mul_apply_fintype,Quaternion.star_mul_self]
  rfl

lemma det_scalar (a : ℝ) : LinearMap.det (a • (LinearMap.id : Module.End ℝ (QCol Unit))) = a ^ 4 := by
  rw [LinearMap.det_smul, valQ.finrank_eq, Quaternion.finrank_eq_four,LinearMap.det_id,mul_one]

lemma block_det (A : HMat I) (B : HMat J) (a : ℝ)
    (hb : u.b * A.mat = B.mat * u.b) (he : u.e.adj * A.mat = a • u.e.adj) :
    A.det = B.det * |a| := by
  let S : Module.End ℝ (QCol Unit) := a • LinearMap.id
  have conj : u.coords.toLinearMap.comp
      ((QMat.colMap A.mat).comp u.coords.symm.toLinearMap) =
      (QMat.colMap B.mat).prodMap S := by
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := u.coords.surjective z
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    change (u.b * (A.mat * x),u.e.adj * (A.mat * x)) =
      (B.mat * (u.b * x), a • (u.e.adj * x))
    rw [← QMat.mul_assoc,hb,QMat.mul_assoc,← QMat.mul_assoc u.e.adj,he,QMat.smul_mul]
  have hd := (LinearMap.det_conj (QMat.colMap A.mat) u.coords).symm
  rw [conj,LinearMap.det_prodMap] at hd
  unfold S at hd
  rw [det_scalar] at hd
  unfold HMat.det QMat.gdet
  rw [hd,abs_mul,abs_pow,Real.sqrt_mul (abs_nonneg _),
    Real.sqrt_mul (Real.sqrt_nonneg _)]
  have sq : Real.sqrt (Real.sqrt (|a| ^ 4)) = |a| := by
    rw [show |a| ^ 4 = (|a| ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq (abs_nonneg _)]
  rw [sq]

lemma block_quad (A : HMat I) (B : HMat J) (a : ℝ)
    (hb : u.b * A.mat = B.mat * u.b) (he : u.e.adj * A.mat = a • u.e.adj) (x : QCol I) :
    A.quad x = B.quad (u.b * x) + a * Quaternion.normSq (valQ (u.e.adj * x)) := by
  have e : A.mat * x =
      u.b.adj * (B.mat * (u.b * x)) + u.e * (a • (u.e.adj * x)) := by
    conv_lhs => rw [← u.left (A.mat * x)]
    rw [← QMat.mul_assoc u.b,hb,QMat.mul_assoc B.mat,← QMat.mul_assoc u.e.adj,he,
      QMat.smul_mul]
  rw [HMat.quad,QMat.mul_assoc,e,← tr_sq,HMat.quad]
  simp only [QMat.mul_add,QMat.mul_smul,QMat.adj_mul,QMat.adj_adj,QMat.mul_assoc,
    QMat.tr_add,QMat.tr_smul]

lemma subPos {A : HMat I} (h : A.PosDef) : (A.push u.b).PosDef := by
  intro x hx
  have nz : u.b.adj * x ≠ 0 := by
    intro e
    have t := congrArg (fun z : QCol I => u.b * z) e
    change u.b * (u.b.adj * x) = u.b * (0 : QCol I) at t
    rw [← QMat.mul_assoc,u.bb,QMat.one_mul,QMat.mul_zero] at t
    exact hx t
  simpa only [HMat.quad,HMat.mat_push,QMat.adj_mul,QMat.adj_adj,QMat.mul_assoc] using h nz

lemma block_pos (A : HMat I) (B : HMat J) (a : ℝ)
    (hb : u.b * A.mat = B.mat * u.b) (he : u.e.adj * A.mat = a • u.e.adj)
    (p : B.PosDef) (ha : 0 < a) : A.PosDef := by
  intro x hx
  rw [u.block_quad A B a hb he x]
  by_cases h : u.b * x = 0
  · have hn : u.e.adj * x ≠ 0 := by
      intro h'
      apply hx
      simpa only [h,h',QMat.mul_zero,add_zero] using (u.left x).symm
    have hh : valQ (u.e.adj * x) ≠ 0 := (map_ne_zero_iff valQ valQ.injective).mpr hn
    rw [h,HMat.quad_zero,zero_add]
    exact mul_pos ha (lt_of_le_of_ne Quaternion.normSq_nonneg
      (Ne.symm (Quaternion.normSq_ne_zero.mpr hh)))
  · exact add_pos_of_pos_of_nonneg (p h) (mul_nonneg ha.le Quaternion.normSq_nonneg)

lemma block_detP (A : HMat I) (B : HMat J) (a : ℝ)
    (hb : u.b * A.mat = B.mat * u.b) (he : u.e.adj * A.mat = a • u.e.adj)
    (p : B.PosDef) :
    A.detP = B.detP * max a 0 := by
  by_cases h : 0 < a
  · rw [(u.block_pos A B a hb he p h).detP_eq, p.detP_eq, u.block_det A B a hb he,
      abs_of_pos h,max_eq_left h.le]
  · have bad : ¬ A.PosDef := by
      intro pos
      have ht := pos u.inject_e
      rw [u.block_quad A B a hb he,u.be,HMat.quad_zero,zero_add] at ht
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h)
        Quaternion.normSq_nonneg)) ht
    rw [HMat.detP_of_not_posDef bad,max_eq_right (not_lt.mp h),mul_zero]

/- A reflection whose exceptional column is -e + b* x. It fixes all the
   other basis columns. We use the same determinant lemma as for the chart. -/
def mirror (x : QCol J) : QMat I I :=
  u.b.adj * u.b + (u.b.adj * x - u.e) * u.e.adj

lemma mir_b (x : QCol J) : u.mirror x * u.b.adj = u.b.adj := by
  simp only [mirror,QMat.add_mul,QMat.mul_assoc,u.bb,u.eb,QMat.mul_one,
    QMat.mul_zero,add_zero]

lemma mir_e (x : QCol J) : u.mirror x * u.e = u.b.adj * x - u.e := by
  simp only [mirror,QMat.add_mul,QMat.mul_assoc,u.be,u.ee,QMat.mul_one,
    QMat.mul_zero,zero_add]

lemma twice (x : QCol J) : u.mirror x * u.mirror x = 1 := by
  conv_lhs => rhs; unfold mirror
  rw [QMat.mul_add, ← QMat.mul_assoc, u.mir_b,← QMat.mul_assoc, QMat.mul_sub,
    ← QMat.mul_assoc,u.mir_b,u.mir_e,sub_sub_cancel,u.total]

lemma mir_e_left (x : QCol J) : u.e.adj * u.mirror x = -u.e.adj := by
  unfold mirror
  rw [QMat.mul_add,← QMat.mul_assoc,u.eb,QMat.zero_mul,zero_add,← QMat.mul_assoc,
    QMat.mul_sub,← QMat.mul_assoc,u.eb,u.ee,QMat.zero_mul,zero_sub,
    QMat.neg_mul,QMat.one_mul]

lemma restrict_B (A : HMat I) (x : QCol J) :
    (A.pull (u.mirror x)).push u.b = A.push u.b := by
  have e := congrArg QMat.adj (u.mir_b x)
  simp only [QMat.adj_mul,QMat.adj_adj] at e
  apply HMat.mat_injective
  rw [HMat.mat_push,HMat.mat_pull,← QMat.mul_assoc,← QMat.mul_assoc,e,
    QMat.mul_assoc _ (u.mirror x),u.mir_b,HMat.mat_push]

lemma null_cross (A : HMat I) (x : QCol J)
    (hx : (A.push u.b).mat * x = u.b * A.mat * u.e) :
    u.b * (A.pull (u.mirror x)).mat * u.e = 0 := by
  have e := congrArg QMat.adj (u.mir_b x)
  simp only [QMat.adj_mul,QMat.adj_adj] at e
  rw [HMat.mat_pull,← QMat.mul_assoc,← QMat.mul_assoc,e,
    QMat.mul_assoc _ (u.mirror x),u.mir_e,QMat.mul_sub,← QMat.mul_assoc]
  exact sub_eq_zero.mpr hx

lemma row_B (A : HMat I) (hx : u.b * A.mat * u.e = 0) :
    u.b * A.mat = (A.push u.b).mat * u.b := by
  calc
    _ = (u.b * A.mat) * (u.b.adj * u.b + u.e * u.e.adj) := by rw [u.total,QMat.mul_one]
    _ = _ := by rw [QMat.mul_add,← QMat.mul_assoc,← QMat.mul_assoc _ u.e,hx,
                    QMat.zero_mul, add_zero,HMat.mat_push]

lemma row_e (A : HMat I) (hx : u.b * A.mat * u.e = 0) :
    u.e.adj * A.mat = A.quad u.e • u.e.adj := by
  have e := congrArg QMat.adj hx
  simp only [QMat.adj_mul,HMat.mat_adj,QMat.adj_zero,← QMat.mul_assoc] at e
  have real : u.e.adj * A.mat * u.e = A.quad u.e • (1 : QMat Unit Unit) := by
    have t := QMat.self_add_adj_unit (u.e.adj * A.mat * u.e)
    rw [QMat.adj_mul,QMat.adj_mul,HMat.mat_adj,QMat.adj_adj,
        ← QMat.mul_assoc, mul_smul, two_smul ℝ] at t
    exact (smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0))
      (by simp only [two_smul ℝ, HMat.quad]; exact t)
  calc
    _ = (u.e.adj * A.mat) * (u.b.adj * u.b + u.e * u.e.adj) := by rw [u.total,QMat.mul_one]
    _ = _ := by rw [QMat.mul_add,← QMat.mul_assoc,e,QMat.zero_mul, zero_add,
      ← QMat.mul_assoc,real,QMat.smul_mul,QMat.one_mul]

lemma profile (A : HMat I) : ∃ a : ℝ, ∀ t : ℝ,
    (A + t • u.e.cov).detP = (A.push u.b).detP * max (a + t) 0 := by
  have rest (t : ℝ) : (A + t • u.e.cov).push u.b = A.push u.b := by
    apply HMat.mat_injective
    rw [HMat.mat_push,HMat.mat_push,HMat.mat_add,HMat.mat_smul,HMat.mat_cov,
      QMat.mul_add,QMat.mul_smul,← QMat.mul_assoc,u.be,QMat.zero_mul,smul_zero,add_zero]
  by_cases p : (A.push u.b).PosDef
  case neg =>
    refine ⟨0,fun t => ?_⟩
    have bad : ¬ (A + t • u.e.cov).PosDef :=
      fun h => p ((rest t) ▸ u.subPos h)
    rw [HMat.detP_of_not_posDef bad,HMat.detP_of_not_posDef p,zero_mul]
  obtain ⟨x,hx⟩ := onto p (u.b * A.mat * u.e)
  let C := A.pull (u.mirror x)
  have pC : (C.push u.b).PosDef := by unfold C; rwa [u.restrict_B]
  have cross : u.b * C.mat * u.e = 0 := u.null_cross A x hx
  refine ⟨C.quad u.e, fun t => ?_⟩
  have shift : (A + t • u.e.cov).pull (u.mirror x) = C + t • u.e.cov := by
    have e := congrArg QMat.adj (u.mir_e_left x)
    simp only [QMat.adj_mul,QMat.adj_adj,QMat.adj_neg] at e
    apply HMat.mat_injective
    unfold C
    simp only [HMat.mat_pull,HMat.mat_add,HMat.mat_smul,HMat.mat_cov,
      QMat.mul_add,QMat.add_mul,QMat.mul_smul,QMat.smul_mul,QMat.mul_assoc,u.mir_e_left,
      QMat.mul_neg]
    rw [← QMat.mul_assoc (u.mirror x).adj u.e, e, QMat.neg_mul, neg_neg]
  rw [← reflDet _ _ (u.twice x),shift,← u.restrict_B A x]
  apply u.block_detP _ _ _ _ _ pC
  · rw [HMat.mat_add,HMat.mat_smul,HMat.mat_cov,QMat.mul_add,QMat.mul_smul,
      ← QMat.mul_assoc u.b u.e,u.be,QMat.zero_mul,smul_zero,add_zero,u.row_B C cross]
  · rw [HMat.mat_add,HMat.mat_smul,HMat.mat_cov,QMat.mul_add,QMat.mul_smul,
      ← QMat.mul_assoc u.e.adj u.e,u.ee,QMat.one_mul,u.row_e C cross,add_smul]

end Splitting
/- Specialization to a principal submatrix in an arbitrary finite set of
   coordinates. The ambient type need not be finite. -/
lemma sel [Finite I] (f : I → J) (M : QMat J K) (i : I) (k : K) :
    (QMat.select f * M) i k = M (f i) k := by
  classical
  rw [QMat.mul_apply,finsum_eq_single _ (f i)]
  · simp [QMat.select_apply]
  · intro j hj
    simp [QMat.select_apply, Ne.symm hj]

lemma iso [Finite I] {f : I → J} (h : Function.Injective f) :
    QMat.select f * (QMat.select f).adj = 1 := by
  classical
  apply QMat.ext
  intro i j
  rw [sel,QMat.adj_apply,QMat.select_apply,QMat.one_apply]
  by_cases e : i = j
  · subst j; simp
  · rw [if_neg (fun t => e (h t).symm), if_neg e,star_zero]

lemma sels [Finite I] [Finite J] (f : I → J) (g : J → K) :
    QMat.select f * QMat.select g = QMat.select (g ∘ f) := by
  classical
  apply QMat.ext
  intro i j
  rw [sel,QMat.select_apply,QMat.select_apply]
  rfl

variable [DecidableEq I] {s : Finset I} {i : I}

def inc (i : I) (s : Finset I) (x : s.erase i) : s :=
  ⟨x.val, (Finset.mem_erase.mp x.property).2⟩

lemma inc_inj : Function.Injective (inc i s) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : s => z.val) h)

def pick (hi : i ∈ s) (_ : Unit) : s := ⟨i,hi⟩

lemma sep (hi : i ∈ s) :
    QMat.select (inc i s) * (QMat.select (pick hi)).adj = 0 := by
  apply QMat.ext
  intro x y
  have h : pick hi y ≠ inc i s x := fun e =>
    (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val e.symm)
  rw [sel,QMat.adj_apply,QMat.select_apply,if_neg h,star_zero,QMat.zero_apply]

lemma total (hi : i ∈ s) :
    (QMat.select (inc i s)).adj * QMat.select (inc i s) +
      (QMat.select (pick hi)).adj * QMat.select (pick hi) = 1 := by
  apply QMat.ext
  intro x y
  rw [QMat.add_apply,QMat.one_apply,QMat.mul_apply_fintype,QMat.mul_apply_fintype]
  conv_lhs => rhs; rw [Fintype.sum_unique, show (default : Unit) = () from rfl]
  by_cases hx : x.val = i
  · have hx' : x = pick hi () := Subtype.ext hx
    have hn (z : s.erase i) : inc i s z ≠ x := by
      intro e
      exact (Finset.mem_erase.mp z.property).1 ((congrArg Subtype.val e).trans hx)
    simp only [QMat.adj_apply,QMat.select_apply,hn,if_false,star_zero,zero_mul,Finset.sum_const_zero,
      zero_add]
    simp [hx']
  · let a : s.erase i := ⟨x.val, Finset.mem_erase.mpr ⟨hx,x.property⟩⟩
    have ha : inc i s a = x := rfl
    have hn : pick hi () ≠ x := fun e => hx (congrArg Subtype.val e.symm)
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · simp [QMat.adj_apply,QMat.select_apply,ha,hn]
    · intro z _ hz
      have ne : inc i s z ≠ x := fun e => hz (inc_inj (e.trans ha.symm))
      simp [QMat.adj_apply,QMat.select_apply,ne]

def onSet (hi : i ∈ s) : Splitting s (s.erase i) where
  b := QMat.select (inc i s)
  e := (QMat.select (pick hi)).adj
  bb := iso inc_inj
  ee := by rw [QMat.adj_adj]; exact iso (fun _ _ _ => Subsingleton.elim _ _)
  be := sep hi
  total := by rw [QMat.adj_adj]; exact total hi

lemma keep (hi : i ∈ s) (A : HMat I) :
    (A.restr s).push (onSet hi).b = A.restr (s.erase i) := by
  apply HMat.mat_injective
  simp only [onSet,HMat.restr,HMat.mat_push,HMat.mat_select]
  rw [← QMat.mul_assoc,← QMat.mul_assoc, sels,QMat.mul_assoc _ (QMat.select _).adj,
    ← QMat.adj_mul,sels]
  rfl

lemma which (hi : i ∈ s) :
    QMat.select (@Subtype.val I (fun i => i ∈ s)) * (QMat.unitRow i).adj = (onSet hi).e := by
  apply QMat.ext
  rintro x ⟨⟩
  have e : pick hi () = x ↔ x.val = i :=
    ⟨fun h => congrArg Subtype.val h.symm,fun h => Subtype.ext h.symm⟩
  simp only [onSet,sel,QMat.adj_apply,QMat.select_apply,e,QMat.unitRow,
    QMat.single_apply,true_and]

lemma update_coord (hi : i ∈ s) (A : HMat I) (t : ℝ) :
    (A + t • (QMat.unitRow i).sq).restr s = A.restr s + t • (onSet hi).e.cov := by
  apply HMat.mat_injective
  have e := congrArg QMat.adj (which hi)
  rw [QMat.adj_mul,QMat.adj_adj] at e
  simp only [HMat.restr,HMat.mat_select,HMat.mat_add,HMat.mat_smul,
    HMat.mat_sq,HMat.mat_cov,QMat.mul_add,QMat.add_mul,QMat.mul_smul,QMat.smul_mul]
  rw [← QMat.mul_assoc _ (QMat.unitRow i).adj,which hi, QMat.mul_assoc (onSet hi).e,e]

theorem coord_profile_det (hi : i ∈ s) (A : HMat I) :
    ∃ a : ℝ, ∀ t : ℝ,
      ((A + t • (QMat.unitRow i).sq).restr s).detP =
        (A.restr (s.erase i)).detP * max (a + t) 0 := by
  obtain ⟨a,ha⟩ := (onSet hi).profile (A.restr s)
  refine ⟨a, fun t => ?_⟩
  rw [update_coord hi, ha t,keep hi]


end DiagLaw
end

noncomputable section
open Conjectures.Bsd.SeedC03
open scoped Quaternion
namespace DiagLaw
variable {I J : Type} [Finite I] [Finite J]
lemma invQ {q : ℍ} (h : q ≠ 0) : QMat.scalar q⁻¹ * QMat.scalar q = 1 := by
  apply QMat.ext
  intro i j
  simp [QMat.mul_apply_fintype, QMat.one_apply, inv_mul_cancel₀ h, Subsingleton.elim i j]

lemma timesQ (q : ℍ) : QMat.scalar q * (QMat.scalar q).adj =
    Quaternion.normSq q • (1 : QMat Unit Unit) := by
  apply QMat.ext
  rintro ⟨⟩ ⟨⟩
  simp [QMat.mul_apply_fintype, QMat.adj_apply, QMat.one_apply, QMat.smul_apply,
    Quaternion.self_mul_star]
  rw [← Quaternion.coe_one,Quaternion.smul_coe,mul_one]

lemma aim (u : Splitting I J) (w : QCol I) {q : ℍ}
    (h : q ≠ 0) (hp : u.e.adj * w = QMat.scalar q) :
    ∃ M : QMat I I, M * M = 1 ∧ M * w = -(u.e * QMat.scalar q) := by
  let x := -(u.b * w * QMat.scalar q⁻¹)
  have hx : x * QMat.scalar q = -(u.b * w) := by
    unfold x
    rw [QMat.neg_mul,QMat.mul_assoc,invQ h,QMat.mul_one]
  refine ⟨u.mirror x,u.twice x,?_⟩
  unfold Splitting.mirror
  rw [QMat.add_mul,QMat.mul_assoc,QMat.mul_assoc _ u.e.adj,hp,QMat.sub_mul,
    QMat.mul_assoc _ x,hx,QMat.mul_neg]
  abel

lemma transformed (A : HMat I) (M : QMat I I) (w e : QCol I) (q : ℍ)
    (h : M * w = -(e * QMat.scalar q)) (t : ℝ) :
    (A + t • w.cov).pull M.adj =
      A.pull M.adj + (t * Quaternion.normSq q) • e.cov := by
  apply HMat.mat_injective
  have key : M * (w * w.adj) * M.adj = Quaternion.normSq q • (e * e.adj) := by
    rw [← QMat.mul_assoc M, QMat.mul_assoc _ w.adj, ← QMat.adj_mul,h,
      QMat.adj_neg,QMat.neg_mul,QMat.mul_neg,neg_neg,QMat.adj_mul,
      QMat.mul_assoc,← QMat.mul_assoc (QMat.scalar q), timesQ,
      QMat.smul_mul,QMat.one_mul,QMat.mul_smul]
  simp only [HMat.mat_pull, QMat.adj_adj,HMat.mat_add,HMat.mat_smul,HMat.mat_cov,
    QMat.mul_add,QMat.add_mul,QMat.mul_smul,QMat.smul_mul,key,smul_smul]

lemma rayProfile (u : Splitting I J) (B : HMat I) (w : QCol I)
    {q : ℍ} (h : q ≠ 0) (hp : u.e.adj * w = QMat.scalar q) :
    ∃ a K : ℝ, 0 ≤ K ∧ ∀ t : ℝ,
      (B + t • w.cov).detP = K * max (a + t) 0 := by
  obtain ⟨M,hm,hw⟩ := aim u w h hp
  have hm' : M.adj * M.adj = 1 := by rw [← QMat.adj_mul,hm,QMat.adj_one]
  obtain ⟨a,ha⟩ := u.profile (B.pull M.adj)
  let r := Quaternion.normSq q
  have hr : 0 < r := lt_of_le_of_ne Quaternion.normSq_nonneg
    (Quaternion.normSq_ne_zero.mpr h).symm
  refine ⟨a / r, ((B.pull M.adj).push u.b).detP * r,
    mul_nonneg (HMat.detP_nonneg _) hr.le, fun t => ?_⟩
  rw [← reflDet _ _ hm',transformed _ _ _ _ _ hw,ha,
    mul_assoc,mul_max_of_nonneg _ _ hr.le,mul_zero,mul_add,mul_div_cancel₀ _ hr.ne', mul_comm r t]

lemma principal {s : Finset ℕ} (A : HMat ℕ) (v : QRow ℕ) (hs : v.Cols s)
    (hne : v ≠ 0) :
    ∃ a K : ℝ, 0 ≤ K ∧ ∀ t : ℝ,
      ((A + t • v.sq).restr s).detP = K * max (a + t) 0 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, v () i ≠ 0 := by
    by_contra! h
    apply hne
    apply QMat.ext
    rintro ⟨⟩ j
    exact h j
  have his : i ∈ s := hs hi
  let w := QMat.select (@Subtype.val ℕ (fun j => j ∈ s)) * v.adj
  have he : (onSet his).e.adj * w = QMat.scalar (star (v () i)) := by
    apply QMat.ext
    rintro ⟨⟩ ⟨⟩
    simp only [onSet,QMat.adj_adj,w,sel,QMat.adj_apply,QMat.scalar_apply,pick]
  have hn : star (v () i) ≠ 0 := by simpa
  obtain ⟨a,K,hK,ha⟩ := rayProfile (onSet his) (A.restr s) w hn he
  refine ⟨a,K,hK, fun t => ?_⟩
  have hc : (A + t • v.sq).restr s = A.restr s + t • w.cov := by
    apply HMat.mat_injective
    simp only [HMat.restr,HMat.mat_select,HMat.mat_add,HMat.mat_smul,HMat.mat_cov,
      HMat.mat_sq,w,QMat.adj_mul,QMat.adj_adj,QMat.mul_add,QMat.add_mul,
      QMat.mul_smul,QMat.smul_mul,QMat.mul_assoc]
  rw [hc, ha]
end DiagLaw
end

theorem Conjectures.Bsd.ClosureVmarkDetpRayProfile : (∀ {s : Finset ℕ} {A : Conjectures.Bsd.SeedC03.HMat ℕ} {v : Conjectures.Bsd.SeedC03.QRow ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Ray v → ∃ a K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, ((A + t • v.sq).restr s).detP = K * max (a + t) 0) := by
  intro s A v hv
  exact DiagLaw.principal A v hv.1 hv.2.2
