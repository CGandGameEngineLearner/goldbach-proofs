import Conjectures.Bsd.ClosureP03TowerExistence
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open Conjectures.Bsd
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 (WallDom Wall WallRep)
open Conjectures.Bsd.TowerUnified
open scoped Quaternion
noncomputable section
namespace BlindLength
open scoped Classical

abbrev Idx := ULift.{1} ℕ
abbrev Vect := Idx → KB
abbrev Obj := ULift.{1} Bool
abbrev Endo := Vect →+ Vect

def whole : Obj := ⟨true⟩
def emptyObj : Obj := ⟨false⟩

def sub (i : Bool) (x : Vect) (n : Idx) : KB :=
  if (n.down = 2 * (n.down / 2)) = (i = false) then x ⟨n.down / 2⟩ else 0

def inject (i : Bool) : Endo where
  toFun := sub i
  map_zero' := by ext n; simp [sub]
  map_add' := by intro x y; ext n; simp [sub]; split <;> simp

def project (i : Bool) : Endo where
  toFun x n := x ⟨2 * n.down + i.toNat⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem project_join (i : Bool) (x y : Vect) :
    project i (inject false x + inject true y) = if i then y else x := by
  funext n
  have t : (2 * n.down + 1) / 2 = n.down := by omega
  have t' : (2 * n.down) / 2 = n.down := by omega
  cases i <;> simp [project, inject, sub, t, t']

theorem join_project (z : Vect) :
    inject false (project false z) + inject true (project true z) = z := by
  funext n
  by_cases h : n.down = 2 * (n.down / 2)
  · have e : 2 * (n.down / 2) = n.down := h.symm
    simp [inject, project, sub, e]
  · have e : 2 * (n.down / 2) + 1 = n.down := by omega
    simp [inject, project, sub, h, e]

def fiber (x : Obj) : AddSubgroup Vect := if x.down then ⊤ else ⊥
def pr (x : Obj) : Endo := if x.down then AddMonoidHom.id _ else 0
def hom (x y : Obj) : AddSubgroup Endo := if x.down && y.down then ⊤ else ⊥
def plus (x y : Obj) : Obj := ⟨x.down || y.down⟩
def left (x y : Obj) : Endo := if y.down then if x.down then project false else 0 else pr x
def right (x y : Obj) : Endo := if x.down then if y.down then project true else 0 else pr y
def il (x y : Obj) : Endo := if y.down then if x.down then inject false else 0 else pr x
def ir (x y : Obj) : Endo := if x.down then if y.down then inject true else 0 else pr y

def sheet : Sheet where
  Ob := Obj
  El := Vect
  adm _ := True
  fiber := fiber
  pr := pr
  arrows := hom
  zero := emptyObj
  plus := plus
  fst := left
  snd := right
  inl := il
  inr := ir
  adm_bot := trivial
  adm_inf _ _ := trivial
  adm_sup _ _ := trivial
  adm_fiber _ := trivial
  pr_mem := by rintro ⟨_|_⟩ x <;> simp [pr,fiber]
  pr_self := by rintro ⟨_|_⟩ x hx <;> simp_all [pr,fiber]
  pr_ne := by rintro ⟨_|_⟩ ⟨_|_⟩ x h hx <;> simp_all [pr,fiber]
  adm_closed := by
    rintro U _ ⟨_|_⟩ x h <;> simp [pr,h]
  adm_finite := by
    intro U _
    exact ⟨{whole}, fun x _ => by rw [Finset.sum_singleton]; rfl⟩
  src_rule := by rintro ⟨_|_⟩ ⟨_|_⟩ f h x <;> simp_all [hom,pr]
  tgt_rule := by rintro ⟨_|_⟩ ⟨_|_⟩ f h x <;> simp_all [hom,fiber]
  adm_map _ _ := trivial
  adm_comap _ _ := trivial
  id_rule := by rintro ⟨_|_⟩ <;> simp [hom,pr]
  comp_rule := by
    rintro ⟨_|_⟩ ⟨_|_⟩ ⟨_|_⟩ f g hf hg <;> simp_all [hom]
  fiber_zero := rfl
  fst_rule := by rintro ⟨_|_⟩ ⟨_|_⟩ <;> simp [hom,plus,left,pr]
  snd_rule := by rintro ⟨_|_⟩ ⟨_|_⟩ <;> simp [hom,plus,right,pr]
  inl_rule := by rintro ⟨_|_⟩ ⟨_|_⟩ <;> simp [hom,plus,il,pr]
  inr_rule := by rintro ⟨_|_⟩ ⟨_|_⟩ <;> simp [hom,plus,ir,pr]
  fst_pair := by rintro ⟨_|_⟩ ⟨_|_⟩ x y <;> simp [left,il,ir,pr,project_join]
  snd_pair := by rintro ⟨_|_⟩ ⟨_|_⟩ x y <;> simp [right,il,ir,pr,project_join]
  pair_fst_snd := by
    rintro ⟨_|_⟩ ⟨_|_⟩ x <;> simp [left,right,il,ir,pr,plus,join_project]
  graph_rule := by
    rintro ⟨_|_⟩ ⟨_|_⟩ f hf hg _
    all_goals simp [hom,pr,fiber] at *
    · exact AddMonoidHom.ext (fun x => hg x)
    · exact AddMonoidHom.ext (fun x => (hf x).symm)
    · exact AddMonoidHom.ext (fun x => hg x)

instance : sheet.Length where
  eval _ := 0
  zero := rfl
  val _ _ := rfl
  map _ _ _ := add_zero _
  mono _ _ _ := le_rfl

abbrev Grade := HMat ℕ
abbrev valid := (WallDom.rat {0}).Valid

lemma equivZero : HMatEquiv ℕ (0 : Grade) = 0 := by
  apply SeedEcTower.HMat.ext_apply
  intro i j
  rfl

lemma atZero (A : Grade) :
    (HMatEquiv ℕ A).quad (SeedEcTower.QMat.unitCol 0) = (A.mat 0 0).re := by
  let v := SeedEcTower.QMat.unitCol 0
  have vr : v.Rows {0} := by
    intro i j h
    by_contra hi
    simp at hi
    simp [v, SeedEcTower.QMat.unitCol, SeedEcTower.QMat.single_apply, hi] at h
  have vc : v.adj.Cols {0} := by
    intro i j h
    by_contra hj
    simp at hj
    simp [v, SeedEcTower.QMat.unitCol, SeedEcTower.QMat.single_apply, hj] at h
  change (v.adj * (HMatEquiv ℕ A).mat * v).tr = _
  rw [SeedEcTower.QMat.tr_fintype]
  simp only [SeedEcTower.QMat.mul_apply_of_rows _ vr, SeedEcTower.QMat.mul_apply_of_cols vc,
    Finset.sum_singleton]
  simp [v, SeedEcTower.QMat.unitCol, SeedEcTower.QMat.single_apply, hmatEquiv_apply]

lemma oneSpot {H : Grade} (h : valid H) (hz : (H.mat 0 0).re = 0) : H = 0 := by
  obtain ⟨q,hq⟩ := SeedC04.mem_qRat.mp (show H.mat 0 0 ∈ SeedC04.qRat from h.2 0 0)
  have he : (↑(q : ℝ) : ℍ) = H.mat 0 0 := (Quaternion.coe_ratCast q).trans hq
  rw [← he] at hz
  have hq0 : (q : ℝ) = 0 := hz
  apply HMat.ext_apply
  intro i j
  change H.mat i j = 0
  by_contra he'
  have ei := Finset.mem_singleton.mp (h.1.1 he')
  have ej := Finset.mem_singleton.mp (h.1.2 he')
  rw [ei, ej, ← he, hq0, Quaternion.coe_zero] at he'
  exact he' rfl

lemma opp {T : SeedEcTower.Tower} [T.Laws] {H K : Grade} (hH : valid H)
    {u v : T.A} (hu : u ∈ towerH T H) (hv : v ∈ towerH T K) (hn : u ≠ 0)
    (hm : v ≠ 0) (hz : H + K = 0) : H = 0 := by
  have ha := SeedEcTower.HMat.quad_nonneg (T.nonneg hu hn) (SeedEcTower.QMat.unitCol 0)
  have hb := SeedEcTower.HMat.quad_nonneg (T.nonneg hv hm) (SeedEcTower.QMat.unitCol 0)
  have e := congrArg (fun X : Grade => (HMatEquiv ℕ X).quad (SeedEcTower.QMat.unitCol 0)) hz
  rw [hmatEquiv_add, SeedEcTower.HMat.add_quad, equivZero, SeedEcTower.HMat.zero_quad] at e
  apply oneSpot hH
  rw [← atZero]
  linarith only [ha,hb,e]

def X (A : Grade) : sheet.Ob := if A = 0 then whole else emptyObj

def mulV (a : KB) : Endo where
  toFun x n := a * x n
  map_zero' := funext fun _ => mul_zero _
  map_add' _ _ := funext fun _ => mul_add _ _ _

def value (A H : Grade) (a : KB) := if A = 0 ∧ H = 0 then a else 0

def edge (A H : Grade) (a : KB) : sheet.Arr where
  src := X A
  tgt := X (A + H)
  run := mulV (value A H a)
  good := by
    change mulV (value A H a) ∈ hom (X A) (X (A+H))
    by_cases h : A = 0 ∧ H = 0
    · rw [h.1,h.2,zero_add]
      simp [hom,X,whole]
    · have e : mulV (value A H a) = 0 := by
        ext v n
        change value A H a * v n = 0
        rw [value, if_neg h, zero_mul]
      rw [e]
      exact AddSubgroup.zero_mem _

lemma action (A H : Grade) (a : KB) (x : Vect) (n : Idx) :
    (edge A H a).run x n = value A H a * x n := rfl

lemma edgeId (A : Grade) : edge A 0 1 = (X A).id := by
  refine Arr.ext rfl (by change X (A+0) = X A; rw [add_zero]) ?_
  intro x
  change mulV (value A 0 1) x = pr (X A) x
  funext n
  by_cases h : A = 0 <;> simp [value,h,X,whole,emptyObj,pr,mulV] <;> rfl

lemma edgeAdd (A H : Grade) (a b : KB) :
    edge A H (a+b) = edge A H a + edge A H b := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [Arr.add_apply (show (edge A H a).Par (edge A H b) from ⟨rfl,rfl⟩)]
  change mulV (value A H (a+b)) x = mulV (value A H a) x + mulV (value A H b) x
  funext n
  simp only [mulV, AddMonoidHom.coe_mk, Pi.add_apply, value]
  split <;> simp [add_mul]

lemma two (A H K : Grade) (a b : KB)
    (h : H + K = 0 → a ≠ 0 → b ≠ 0 → H = 0) :
    edge A (H+K) (b*a) = (edge (A+H) K b).comp (edge A H a) := by
  refine Arr.ext rfl (by change X (A+(H+K)) = X (A+H+K); rw [add_assoc]) ?_
  intro x
  change mulV (value A (H+K) (b*a)) x =
    mulV (value (A+H) K b) (mulV (value A H a) x)
  funext n
  by_cases aa : A = 0
  · by_cases ha : a = 0
    · simp [mulV,value,ha]
    by_cases hb : b = 0
    · simp [mulV,value,hb]
    by_cases hh : H + K = 0
    · have hz := h hh ha hb
      rw [hz,zero_add] at hh
      simp [mulV,value,aa,hz,hh,mul_assoc]
    by_cases hk : H = 0
    · simp [mulV,value,aa,hk,show K ≠ 0 by simpa [hk] using hh]
    · simp [mulV,value,aa,hh,hk]
  · simp [mulV,value,aa]

lemma cross (A H K : Grade) (a b : KB) :
    (edge (A+H) K b).comp (edge A H a) = (edge (A+K) H a).comp (edge A K b) := by
  refine Arr.ext rfl (by change X (A+H+K) = X (A+K+H); rw [add_right_comm]) ?_
  intro x
  change mulV (value (A+H) K b) (mulV (value A H a) x) =
    mulV (value (A+K) H a) (mulV (value A K b) x)
  funext n
  by_cases h : A = 0
  · by_cases j : H = 0 <;> by_cases k : K = 0 <;> simp [value,mulV,h,j,k,mul_left_comm]
  · simp [value,mulV,h]

lemma full_empty (A : Grade) (h : A ≠ 0) : (X A).full = ⊥ := by
  apply Cut.sg_injective
  change fiber (X A) = ⊥
  simp [X,h,emptyObj,fiber]

lemma active (A : Grade) (h : (X A).full ≠ ⊥) : A = 0 :=
  by_contra fun hn => h (full_empty A hn)

lemma activeZero : (X 0).full ≠ ⊥ := by
  intro h
  have e : (⊤ : AddSubgroup Vect) = ⊥ := by
    have e := congrArg Cut.sg h
    change fiber (X 0) = ⊥ at e
    simpa [X,whole,fiber] using e
  exact top_ne_bot e

lemma full_one (a : KB) (h : a ≠ 0) : (edge 0 0 a).im = (X 0).full := by
  apply le_antisymm
  · simpa only [show (edge 0 0 a).tgt = X 0 by change X (0+0) = X 0; rw [zero_add]]
      using (edge 0 0 a).im_le_full
  · intro y _
    apply Arr.mem_im.mpr
    change Vect at y
    refine ⟨fun i => y i / a, ?_, ?_⟩
    · change _ ∈ fiber (X 0)
      simp [X,whole,fiber]
    · change mulV (value 0 0 a) _ = y
      funext i
      change value 0 0 a * (y i / a) = y i
      rw [value, if_pos ⟨rfl,rfl⟩, mul_comm, div_mul_cancel₀ _ h]

def walls : WallRep sheet Bool where
  X := X
  d p A := edge A p.wt 1

abbrev dom := WallDom.rat {0}

lemma sizeAdd (p q : Wall Bool) (e : p.v = q.v) :
    (p+q).wt = p.wt + q.wt := by
  change (p.t + q.t) • p.v.sq = p.t • p.v.sq + q.t • q.v.sq
  rw [e, add_smul]

lemma wallsMono (p q : Wall Bool) (e : p.v = q.v) (hp : 0 ≤ p.t) (hq : 0 ≤ q.t)
    (h : p.wt + q.wt = 0) : p.wt = 0 := by
  rw [← sizeAdd p q e] at h
  change (p.t + q.t) • p.v.sq = 0 at h
  rcases smul_eq_zero.mp h with ht | hv
  · rw [Wall.wt, show p.t = 0 by linarith, zero_smul]
  · rw [Wall.wt, hv, smul_zero]

lemma bothEmpty (A H K : Grade) (a b : KB) (h : A+H+K ≠ 0) :
    (edge (A+H) K b).im ⊔ (edge (A+K) H a).im = (X (A+H+K)).full := by
  apply le_antisymm
  · apply sup_le
    · exact Arr.im_le_full _
    · have e : A+K+H = A+H+K := add_right_comm _ _ _
      have tt : (edge (A+K) H a).tgt = X (A+H+K) := congrArg X e
      exact (edge (A+K) H a).im_le_full.trans (le_of_eq (congrArg Ob.full tt))
  · rw [full_empty _ h]
    exact bot_le

theorem wallsOk : walls.IsRat {0} 0 := by
  constructor
  · constructor
    · intros
      exact ⟨rfl,rfl⟩
    · intro A p _ _ h
      change edge A p.wt 1 = (X A).id
      rw [Wall.wt,h,zero_smul,edgeId]
    · intro A p q _ hp hq e
      change edge A (p+q).wt 1 = (edge (A+p.wt) q.wt 1).comp (edge A p.wt 1)
      rw [sizeAdd p q e.1]
      simpa only [mul_one] using two A p.wt q.wt 1 1
        (fun h _ _ => wallsMono p q e.1 hp.nonneg hq.nonneg h)
    · intro A p q _ _ _
      exact cross A p.wt q.wt 1 1
  · intro A p q _ hp hq e ne
    obtain rfl := active A ne
    by_cases h : (0:Grade) + p.wt + q.wt = 0
    · rw [zero_add] at h
      have ep := wallsMono p q e.1 hp.nonneg hq.nonneg h
      have eq : q.wt = 0 := by rwa [ep,zero_add] at h
      change (edge (0+p.wt) q.wt 1).im ⊔ (edge (0+q.wt) p.wt 1).im = (X (0+p.wt+q.wt)).full
      rw [ep,eq,zero_add,zero_add,full_one 1 one_ne_zero,sup_idem]
    · exact bothEmpty 0 p.wt q.wt 1 1 h
  · intro A _
    change (0 : ℝ) = 0 * _
    exact (zero_mul _).symm

variable {T : SeedEcTower.Tower} [T.Laws]

def marking (z : T.A →ₐ[SeedEcTower.KB] SeedEcTower.KB) : MarkMap T sheet :=
  fun H A s => edge A H (z s)

theorem laws (z : T.A →ₐ[SeedEcTower.KB] SeedEcTower.KB) :
    MarkLaws walls dom valid (marking z) := by
  constructor
  · intros
    exact ⟨rfl,rfl⟩
  · intro A _
    change edge A 0 (z 1) = (X A).id
    rw [map_one, edgeId]
  · intro A H s t _ _ _ _
    unfold marking
    rw [map_add,edgeAdd]
  · intro A H K s t _ hh _ hs ht
    unfold marking
    rw [map_mul]
    apply two
    intro he h₁ h₂
    exact opp hh hs ht (fun e => h₁ (by rw [e,map_zero]))
      (fun e => h₂ (by rw [e,map_zero])) he
  · intro A H s p _ _ _ _
    exact cross A p.wt H 1 (z s)

theorem covered (z : T.A →ₐ[SeedEcTower.KB] SeedEcTower.KB) (hz : z ∈ T.pts) :
    MarkCover walls dom valid (marking z) := by
  intro A H s t _ _ _ pen ne
  obtain rfl := active A ne
  by_cases h : (0:Grade)+H+H = 0
  · rw [zero_add, ← two_smul ℕ H] at h
    have he : H = 0 := by
      apply HMat.ext_apply
      intro i j
      have e : H.mat i j + H.mat i j = 0 := by
        rw [two_smul] at h
        exact congrArg (fun B : Grade => B.mat i j) h
      rw [← two_mul] at e
      exact (mul_eq_zero.mp e).resolve_left (by norm_num)
    subst H
    change (edge (0+0) 0 (z t)).im ⊔ (edge (0+0) 0 (z s)).im = (X (0+0+0)).full
    rw [zero_add,zero_add]
    have l (a : KB) : (edge 0 0 a).im ≤ (X 0).full := by
      simpa only [show (edge 0 0 a).tgt = X 0 by change X (0+0) = X 0; rw [zero_add]]
        using (edge 0 0 a).im_le_full
    rcases pen.2.2 z hz with h1|h1
    · rw [full_one _ h1, sup_eq_right.mpr (l _)]
    · rw [full_one _ h1, sup_eq_left.mpr (l _)]
  · exact bothEmpty 0 H H (z s) (z t) h

def step : Grade := (QMat.unitRow 0).sq

lemma unit (i j : ℕ) : step.mat i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  simp only [step, HMat.mat_sq, QMat.mul_apply_fintype, QMat.adj_apply]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [QMat.unitRow,QMat.single_apply,hi,hj]

lemma stepNe : step ≠ 0 := by
  intro h
  have hh := unit 0 0
  simp [h] at hh

lemma stepValid : valid step := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j e
    rw [unit] at e
    split at e
    · simp_all
    · exact (e rfl).elim
  · intro i j e
    rw [unit] at e
    split at e
    · simp_all
    · exact (e rfl).elim
  · intro i j
    rw [unit]
    split
    · exact one_mem _
    · exact zero_mem _

lemma stepRank : step.Step := by
  refine ⟨color 0,QMat.unitRow 0,1,⟨?_,?_⟩,one_pos,by simp [step]⟩
  · intro i j h
    by_cases hj : j = 0
    · exact congrArg color hj.symm
    · simp [QMat.unitRow,QMat.single_apply,hj] at h
  · intro i j
    rw [QMat.unitRow,QMat.single_apply]
    split
    · exact one_mem _
    · exact zero_mem _

lemma emptyValid : valid 0 :=
  ⟨⟨fun _ _ h => (h rfl).elim, fun _ _ h => (h rfl).elim⟩,fun _ _ => zero_mem _⟩

lemma fail (s t : KB) : ¬ ((edge 0 step s).pair (edge 0 step t)).Mono := by
  intro hm
  apply activeZero
  apply le_bot_iff.mp
  apply le_trans _ (le_of_eq (show ((edge 0 step s).pair (edge 0 step t)).ker = ⊥ from hm))
  intro v hv
  apply Arr.mem_ker.mpr
  refine ⟨hv, ?_⟩
  have h (a : KB) : (edge 0 step a) v = 0 := by
    change mulV (value 0 step a) v = (0 : Vect)
    ext i
    simp [mulV,value,stepNe]
  let f := edge 0 step s
  let g := edge 0 step t
  have par : ((f.tgt.inl g.tgt).comp f).Par ((f.tgt.inr g.tgt).comp g) := ⟨rfl,rfl⟩
  change (f.pair g) v = 0
  unfold Arr.pair
  rw [Arr.add_apply par, Arr.comp_apply, Arr.comp_apply, show f v = 0 from h s,
    show g v = 0 from h t, map_zero, map_zero, add_zero]

end BlindLength
end
open BlindLength

theorem Conjectures.Cuts.Refute5602df09b324b63c8e65ba65 : ¬ (∀ {C : Conjectures.Bsd.SeedC03.Sheet} [C.Length] {J : Type} [Nontrivial J] {W : Conjectures.Bsd.SeedC04.WallRep C J} {s : Finset ℕ} {c : ℝ}, W.IsRat s c → ∀ {T : Conjectures.Bsd.SeedEcTower.Tower} [T.Laws] {m : Conjectures.Bsd.TowerUnified.MarkMap T C}, Conjectures.Bsd.TowerUnified.MarkLaws W (Conjectures.Bsd.SeedC04.WallDom.rat s) (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid m → Conjectures.Bsd.TowerUnified.MarkCover W (Conjectures.Bsd.SeedC04.WallDom.rat s) (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid m → ∀ {A H : Conjectures.Bsd.SeedC03.HMat ℕ} {x y : T.A}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid H → H.Step → Conjectures.Bsd.TowerUnified.towerPencil T H x y → ((m H A x).pair (m H A y)).Mono ∧ Conjectures.Bsd.SeedC03.Sheet.Exact ((m H A x).pair (m H A y)) ((-m H (A + H) y).copair (m H (A + H) x))) := by
  intro hh
  obtain ⟨T, _, hl, _⟩ :=
    Conjectures.Bsd.ClosureP03TowerExistence.exists_tower Conjectures.Bsd.SeedEC.Curve.aux
  letI : T.Laws := hl
  obtain ⟨z, hz⟩ : T.pts.Nonempty := by
    by_contra h
    exact zero_ne_one (T.pts_ext (s := 0) (t := 1) (fun p hp => (h ⟨p,hp⟩).elim))
  obtain ⟨u,v,huv⟩ := T.exists_pencil ((hmat_step_iff step).mp stepRank)
  have pen : towerPencil T step u v := ⟨huv.left,huv.right,huv.bpf⟩
  have result := hh wallsOk (laws z) (covered z hz) emptyValid stepValid stepRank pen
  exact fail (z u) (z v) result.1
