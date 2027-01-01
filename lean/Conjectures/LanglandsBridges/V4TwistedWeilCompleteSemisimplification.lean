import Mathlib
import Conjectures.LanglandsBridges.BridgeExcursionCharacterOrbit
import Conjectures.LanglandsBridges.V4TwistedSatakeJordanClass
noncomputable section
namespace TwW
open MvPolynomial
abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
abbrev I2 (n : ℕ) := Fin n × Fin n
abbrev R (k : Type) [Field k] (n : ℕ) := MvPolynomial (I2 n) k
variable {k : Type} [Field k] {n : ℕ}
def ent (x : Mat k n) (t : I2 n) := x t.1 t.2
def Closed (L : Subgroup (Mat k n)ˣ) :=
  ∀ g : (Mat k n)ˣ, (∀ p : R k n, (∀ h : L, eval (ent h.val.val) p = 0) →
    eval (ent g.val) p = 0) → g ∈ L
def varM (k : Type) [Field k] (n : ℕ) : Mat (R k n) n := Matrix.of fun i j => X (i,j)
lemma evM (g : Mat k n) : (eval (ent g)).mapMatrix (varM k n) = g := by
  ext i j
  simp [RingHom.mapMatrix_apply,varM,ent]
def dbl (g : (Mat k n)ˣ) (t : Bool × I2 n) : k :=
  if t.1 then ent g.val t.2 else ent g.inv t.2
lemma clearD (f : MvPolynomial (Bool × I2 n) k) :
    ∃ (m : ℕ) (p : R k n), ∀ g : (Mat k n)ˣ, eval (ent g.val) p = g.val.det^m * eval (dbl g) f := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,by simp⟩
  | add f h hf hh =>
    obtain ⟨a,p,hp⟩ := hf
    obtain ⟨b,q,hq⟩ := hh
    refine ⟨a+b,(varM k n).det^b * p + (varM k n).det^a * q,fun g => ?_⟩
    rw [map_add,map_add,map_mul,map_mul,map_pow,map_pow,RingHom.map_det,evM,hp,hq,pow_add]
    ring
  | mul_X f t hf =>
    obtain ⟨a,p,hp⟩ := hf
    rcases t with ⟨b,i,j⟩
    cases b
    · refine ⟨a+1,p * (varM k n).adjugate i j,fun g => ?_⟩
      have ha : g.val.adjugate = g.val.det • g.inv := by
        rw [← one_mul g.val.adjugate,← g.inv_val,mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,mul_one]
      rw [map_mul,hp,map_mul,eval_X,pow_succ]
      change _ * (eval (ent g.val)).mapMatrix (varM k n).adjugate i j =
        _ * (_ * g.inv i j)
      rw [RingHom.map_adjugate,evM,ha,Matrix.smul_apply,smul_eq_mul]
      ring
    · refine ⟨a,p * X (i,j),fun g => ?_⟩
      rw [map_mul,hp,map_mul,eval_X,eval_X,mul_assoc]
      rfl

lemma closedL {L : Subgroup (Mat k n)ˣ}
    (h : ∀ g : (Mat k n)ˣ, (∀ f, (∀ u ∈ L, eval (dbl u) f = 0) → eval (dbl g) f = 0) → g ∈ L) :
    Closed L := by
  intro g hg
  apply h
  intro f hf
  obtain ⟨m,p,hp⟩ := clearD f
  have e := hg p fun x => by rw [hp,hf x.val x.property,mul_zero]
  rw [hp] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero)

lemma compose {σ : Type} (x : σ → k) (Y : Mat (MvPolynomial σ k) n) (p : R k n) :
    eval x (aeval (ent Y) p) = eval (ent ((eval x).mapMatrix Y)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,aeval_X,eval_X];rfl

lemma leftPoly (a : Mat k n) (p : R k n) : ∃ f : R k n,
    ∀ b : Mat k n, eval (ent b) f = eval (ent (a*b)) p := by
  let Y := (C : k →+* R k n).mapMatrix a * varM k n
  refine ⟨aeval (ent Y) p,fun b => ?_⟩
  rw [compose]
  have e : (eval (ent b)).mapMatrix ((C : k →+* R k n).mapMatrix a) = a := by
    ext i j; simp [RingHom.mapMatrix_apply]
  rw [show Y = _ from rfl,map_mul,e,evM]

variable {Q L H : Subgroup (Mat k n)ˣ}
open scoped Pointwise

lemma decomp (nc : Q ≤ Subgroup.normalizer L) (x : ↥(Q ⊔ L)) :
    ∃ q : Q, q.val⁻¹ * x.val ∈ L := by
  have h : x.val ∈ (↑(Q ⊔ L) : Set (Mat k n)ˣ) := x.property
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ nc] at h
  obtain ⟨a,ha,b,hb,he⟩ := h
  exact ⟨⟨a,ha⟩,by change a⁻¹ * x.val ∈ L; rw [←he,inv_mul_cancel_left];exact hb⟩

lemma fi [Finite Q] (nc : Q ≤ Subgroup.normalizer L) :
    (L.subgroupOf (Q ⊔ L)).FiniteIndex := by
  let H := Q ⊔ L
  let F : Q → H ⧸ L.subgroupOf H := fun a => QuotientGroup.mk (⟨a.val,(le_sup_left : Q ≤ Q ⊔ L) a.property⟩ : H)
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_surjective F
  intro z
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨q,hq⟩ := decomp nc x
  exact ⟨q,QuotientGroup.eq.mpr hq⟩

lemma closedH [Finite Q] (nc : Q ≤ Subgroup.normalizer L) (lc : Closed L) : Closed (Q ⊔ L) := by
  classical
  letI := Fintype.ofFinite Q
  intro g hg
  by_contra gn
  have ex (q : Q) : ∃ f : R k n, eval (ent g.val) f ≠ 0 ∧
      ∀ h : (Mat k n)ˣ, q.val⁻¹ * h ∈ L → eval (ent h.val) f = 0 := by
    have ng : q.val⁻¹ * g ∉ L := by
      intro h
      exact gn (by simpa using (Q ⊔ L).mul_mem ((le_sup_left : Q ≤ Q ⊔ L) q.property) ((le_sup_right : L ≤ Q ⊔ L) h))
    have ne := mt (lc (q.val⁻¹ * g)) ng
    push Not at ne
    obtain ⟨p,hp,hne⟩ := ne
    obtain ⟨f,hf⟩ := leftPoly q.val.inv p
    refine ⟨f,by rw [hf];exact hne,fun h hh => ?_⟩
    rw [hf]
    exact hp ⟨_,hh⟩
  choose f hn hz using ex
  have e := hg (∏ q, f q) fun h => by
    obtain ⟨q,hq⟩ := decomp nc h
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ q) (hz q h.val hq)
  rw [map_prod] at e
  exact (Finset.prod_ne_zero_iff.mpr fun q _ => hn q) e

variable [CharZero k]

lemma unipPoly (u : (Mat k n)ˣ) (hu : IsNilpotent (u.val-1)) (p : R k n) :
    ∃ P : Polynomial k, ∀ r : ℕ, P.eval (r:k) = eval (ent ((u ^ r).val)) p := by
  classical
  let N := u.val - 1
  obtain ⟨m,hm⟩ := hu
  let W (t : I2 n) : Polynomial k := ∑ i ∈ Finset.range m, descPochhammer k i *
    Polynomial.C ((i.factorial : k)⁻¹ * ent (N^i) t)
  have w (t : I2 n) (r : ℕ) : (W t).eval (r:k) = ent (u^r).val t := by
    have a : u.val ^ r = ∑ i ∈ Finset.range m, (r.choose i : k) • N^i := by
      calc
        _ = (N+1)^r := by simp [N]
        _ = ∑ i ∈ Finset.range (r+1), (r.choose i : k) • N^i := by
          rw [(Commute.one_right N).add_pow]
          apply Finset.sum_congr rfl;intro i _
          rw [one_pow,mul_one,Nat.cast_smul_eq_nsmul,nsmul_eq_mul']
        _ = _ := by
          apply Finset.sum_congr_of_eq_on_inter
          · intro i hi he
            have hh : m ≤ i := Nat.le_of_not_gt (mt Finset.mem_range.mpr he)
            rw [pow_eq_zero_of_le hh (show N^m = 0 from hm),smul_zero]
          · intro i hi he
            rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le (Nat.le_of_not_gt (mt Finset.mem_range.mpr he))),Nat.cast_zero,zero_smul]
          · intro i hi hi2; rfl
    rw [Units.val_pow_eq_pow_val,a]
    unfold W ent
    rw [Polynomial.eval_finsetSum, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.eval_mul,Polynomial.eval_C,descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,Matrix.smul_apply,smul_eq_mul]
    have hi : (i.factorial:k) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
    field_simp
  refine ⟨aeval W p,fun r => ?_⟩
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add,Polynomial.eval_add,hp,hq,map_add]
  | mul_X p i hp => rw [map_mul,Polynomial.eval_mul,hp,aeval_X,w,map_mul,eval_X]

lemma unipL (lc : Closed L) (u : (Mat k n)ˣ) (hu : IsNilpotent (u.val-1))
    {d : ℕ} (hd : 0 < d) (hm : u^d ∈ L) : u ∈ L := by
  apply lc
  intro p hp
  obtain ⟨P,hP⟩ := unipPoly u hu p
  have zz : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have h : Function.Injective (fun m : ℕ => ((d*m:ℕ):k)) := fun i j hij =>
      Nat.eq_of_mul_eq_mul_left hd (Nat.cast_injective hij)
    apply (Set.infinite_range_of_injective h).mono
    rintro _ ⟨m,rfl⟩
    change P.eval ((d*m:ℕ):k) = 0
    rw [hP,pow_mul]
    exact hp ⟨_,L.pow_mem hm m⟩
  simpa [zz] using (hP 1).symm

lemma unip_mem (lc : Closed L) (hn : (L.subgroupOf H).Normal) (hf : (L.subgroupOf H).FiniteIndex)
    (u : H) (hu : IsNilpotent (u.val.val - 1)) : u.val ∈ L :=
  unipL lc u.val hu (Subgroup.index_pos (H:=L.subgroupOf H)) (by
    have hp := (L.subgroupOf H).pow_index_mem u
    rwa [Subgroup.mem_subgroupOf,Subgroup.coe_pow] at hp)

def Red (G : Subgroup (Mat k n)ˣ) :=
  ∀ N : Subgroup G, N.Normal → (∀ u : N, IsNilpotent (u.val.val.val - 1)) → N = ⊥

lemma redH (lc : Closed L) (le : L ≤ H) (hn : (L.subgroupOf H).Normal)
    (hf : (L.subgroupOf H).FiniteIndex) (hr : Red L) : Red H := by
  intro N nn nh
  let i := Subgroup.inclusion le
  have e : N.comap i = ⊥ := hr _ (Subgroup.normal_comap i) fun u =>
    nh ⟨i u.val,u.property⟩
  refine eq_bot_iff.mpr fun x hx => ?_
  let a : L := ⟨x.val,unip_mem lc hn hf x (nh ⟨x,hx⟩)⟩
  have ha : a ∈ N.comap i := hx
  rw [e,Subgroup.mem_bot] at ha
  exact Subgroup.mem_bot.mpr (show i a = 1 by rw [ha,map_one])
open OrbitLift (co act)
open ExcMinimal (cl mat V)
variable {m : ℕ} {A B : Fin m → Mat k n}
abbrev Lin (k : Type) [Field k] (n : ℕ) := Mat k n →ₗ[k] Mat k n

lemma interp (ha : LinearIndependent k A) (B : Fin m → Mat k n) :
    ∃ F : Lin k n, ∀ i, F (A i) = B i := by
  let S := Submodule.span k (Set.range A)
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective S.subtype S.ker_subtype
  let b := Module.Basis.span ha
  refine ⟨(b.constr k B).comp p, fun i => ?_⟩
  have h : p (A i) = b i := by
    have e := LinearMap.congr_fun hp (b i)
    rw [LinearMap.comp_apply,LinearMap.id_apply] at e
    simpa [b,Module.Basis.span_apply,S] using e
  rw [LinearMap.comp_apply,h,Module.Basis.constr_basis]

def cj (g : (Mat k n)ˣ) (x : Mat k n) : Mat k n := g.val * x * g.inv

abbrev VR (k : Type) [Field k] (n m : ℕ) := MvPolynomial (OrbitLift.Ind n m) k
def evMat (A : Fin m → Mat k n) : Mat (VR k n m) n →+* Mat k n := (eval (co A)).mapMatrix
def Rep (L : Subgroup (Mat k n)ˣ) (A B : Fin m → Mat k n) (x y : Mat k n) :=
  ∃ T : Mat (VR k n m) n, evMat B T = y ∧ ∀ g : L, evMat (act g.val A) T = cj g.val x

variable {F : Lin k n} {x y z w : Mat k n}

lemma repF (L : Subgroup (Mat k n)ˣ) (e : ∀ i, F (A i) = B i)
    (h : x ∈ Submodule.span k (Set.range A)) : Rep L A B x (F x) := by
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨ExcMinimal.Z k n i,by rw [e];exact ExcMinimal.evZ B i,fun g => ExcMinimal.evZ _ _⟩
  | zero =>
    exact ⟨0, by rw [map_zero,map_zero],fun g => by rw [map_zero];simp [cj]⟩
  | add x y _ _ hx hy =>
    obtain ⟨T,ht,ha⟩ := hx
    obtain ⟨U,hu,hb⟩ := hy
    exact ⟨T+U,by rw [map_add,map_add,ht,hu],fun g => by rw [map_add,ha,hb];simp [cj,mul_add,add_mul]⟩
  | smul a x _ hx =>
    obtain ⟨T,ht,ha⟩ := hx
    have h (D : Fin m → Mat k n) : evMat D ((C a : VR k n m) • T) = a • evMat D T := by
      ext i j
      simp [evMat,RingHom.mapMatrix_apply]
    exact ⟨(C a : VR k n m) • T,by rw [h,ht,map_smul],fun g => by rw [h,ha];simp [cj,Matrix.mul_smul,Matrix.smul_mul]⟩

lemma Rep.mul (h : Rep L A B x y) (h' : Rep L A B z w) : Rep L A B (x*z) (y*w) := by
  obtain ⟨t,ht,ha⟩ := h
  obtain ⟨u,hu,hb⟩ := h'
  refine ⟨t*u,by rw [map_mul,ht,hu],fun g => ?_⟩
  rw [map_mul,ha,hb]
  unfold cj
  simp only [mul_assoc];rw [← mul_assoc g.val.inv,g.val.inv_val,one_mul]

lemma Rep.one (L : Subgroup (Mat k n)ˣ) (A B : Fin m → Mat k n) : Rep L A B 1 1 :=
  ⟨1,map_one _,fun _ => by rw [map_one];simp [cj]⟩

lemma Rep.uniq (hc : cl L A B) (h : Rep L A B x y) (h' : Rep L A B x w) : y = w := by
  obtain ⟨t,rfl,ha⟩ := h
  obtain ⟨u,rfl,hb⟩ := h'
  ext i j
  have he := hc (t i j - u i j) ((ExcMinimal.mem _ _).mpr fun g => by
    rw [map_sub,sub_eq_zero]
    exact congrArg (fun D => D i j) ((ha g).trans (hb g).symm))
  rw [map_sub,sub_eq_zero] at he
  exact he

lemma Rep.transfer (hc : cl L A B) (h : Rep L A B x y) (p : R k n)
    (hp : ∀ g : L, eval (ent (cj g.val x)) p = 0) : eval (ent y) p = 0 := by
  obtain ⟨t,rfl,ha⟩ := h
  have e := hc (aeval (ent t) p) ((ExcMinimal.mem _ _).mpr fun g => by
    rw [compose]; change eval (ent (evMat _ _)) p = _
    rw [ha];exact hp g)
  rw [compose] at e
  exact e

lemma Rep.unit (hc : cl L A B) {a : (Mat k n)ˣ} (h : Rep L A B a.val y) : IsUnit y := by
  have e := h.transfer hc ((varM k n).det - C a.val.det) fun g => by
    rw [map_sub,RingHom.map_det,evM,eval_C]
    unfold cj
    rw [Matrix.det_mul,Matrix.det_mul,mul_comm g.val.val.det,mul_assoc,
      ← Matrix.det_mul,g.val.val_inv,Matrix.det_one,mul_one,sub_self]
  rw [map_sub,RingHom.map_det,evM,eval_C,sub_eq_zero] at e
  rw [Matrix.isUnit_iff_isUnit_det,e,←Matrix.isUnit_iff_isUnit_det]
  exact a.isUnit

lemma Rep.coset (hc : cl L A B) (lc : Closed L) {a b : (Mat k n)ˣ}
    (ha : a ∈ Subgroup.normalizer L) (h : Rep L A B a.val b.val) : b*a⁻¹ ∈ L := by
  have hb : a⁻¹*b ∈ L := by
    apply lc
    intro p hp
    obtain ⟨f,hf⟩ := leftPoly a.inv p
    change eval (ent (a.inv * b.val)) p = 0
    rw [←hf]
    apply h.transfer hc
    intro g
    rw [hf]
    have hn := (Subgroup.mem_normalizer_iff.mp (show a⁻¹ ∈ Subgroup.normalizer (L : Set _) from Subgroup.inv_mem _ ha) g.val).mp g.property
    rw [inv_inv] at hn
    have hm : a⁻¹ * (g.val*a*g.val⁻¹) ∈ L := by
      rw [←mul_assoc,←mul_assoc]
      exact L.mul_mem hn (L.inv_mem g.property)
    exact hp ⟨_,hm⟩
  simpa only [mul_inv_cancel_left] using (Subgroup.mem_normalizer_iff.mp ha _).mp hb

variable [IsAlgClosed k]
lemma Rep.conj (hc : cl L A B) (lc : Closed L) (he : Closed H) (hr : Red H)
    (le : L ≤ H) (hn : (L.subgroupOf H).Normal) (hf : (L.subgroupOf H).FiniteIndex)
    (u : H) (hs : Module.End.IsSemisimple u.val.val.toLin')
    (h : Rep L A B u.val.val y) : ∃ g : L, cj g.val u.val.val = y := by
  let T := fun _ : Fin 1 => u
  have hh := (Crit1197.all AscGlue.ascent ODesc.descent k n 1 H he hr T L le hn hf lc).1
  have big := hh.mpr (by
    intro D hd
    refine ?_
    have sp (W : Submodule k (Fin n → k)) (hw : ∀ _ : Fin 1, ∀ x ∈ W, u.val.val.mulVec x ∈ W) :
        ∃ U : Submodule k (Fin n → k), (∀ _ : Fin 1, ∀ x ∈ U, u.val.val.mulVec x ∈ U) ∧ IsCompl W U := by
      obtain ⟨U,hu,hu'⟩ := Module.End.isSemisimple_iff.mp hs W
        ((Module.End.mem_invtSubmodule _).mpr fun x hx => hw 0 x hx)
      exact ⟨U,fun _ _ hx => (Module.End.mem_invtSubmodule _).mp hu hx,hu'⟩
    obtain ⟨g,hg⟩ := SemTrace.closed_of_split k n 1 (fun _ => u.val.val) sp D
      (fun p hp => hd p fun x => hp x.val)
    exact ⟨⟨g,Subgroup.mem_top _⟩,hg⟩)
  obtain ⟨g,hg⟩ := big (fun _ => y) fun f hp => by
    have z := h.transfer hc (rename (fun i : Fin 1 × I2 n => i.2) f) fun b => by
      rw [eval_rename]
      exact hp b
    rw [eval_rename] at z
    exact z
  exact ⟨g,congrFun hg 0⟩

lemma linformula (f : Lin k n) (M : Mat k n) :
    f M = ∑ i, ∑ j, M i j • f (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp_rw [map_sum, ← map_smul, Matrix.smul_single, smul_eq_mul,mul_one]

lemma subclosed (S : Submodule k (Mat k n)) {x : Mat k n}
    (hx : ∀ p : R k n, (∀ y ∈ S, eval (ent y) p = 0) → eval (ent x) p = 0) : x ∈ S := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S x).mp
  intro f hf
  let p : R k n := ∑ i, ∑ j, X (i,j) * C (f (Matrix.single i j 1))
  have e (y : Mat k n) : eval (ent y) p = f y := by
    conv_rhs => rw [Matrix.matrix_eq_sum_single y]
    simp only [p,map_sum,map_mul,eval_X,eval_C,ent]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [←smul_eq_mul,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
  rw [←e]
  apply hx
  intro y hy;rw [e];exact (Submodule.mem_dualAnnihilator _).mp hf _ hy

def invS (X : Mat k n) (D : Submodule k (Fin n → k)) := ∀ v ∈ D, X.mulVec v ∈ D
def Split (S : Subalgebra k (Mat k n)) (F : Lin k n) :=
  ∀ D : Submodule k (Fin n → k), (∀ x ∈ S, invS (F x) D) →
    ∃ U, (∀ x ∈ S, invS (F x) U) ∧ IsCompl D U

def Project (L H : Subgroup (Mat k n)ˣ) (S : Subalgebra k (Mat k n)) (F : Lin k n) :=
  F 1 = 1 ∧ (∀ x ∈ S, ∀ y ∈ S, F (x*y) = F x * F y) ∧ Split S F ∧
    ∀ a : H, a.val.val ∈ S →
      (∃ b : (Mat k n)ˣ, F a.val.val = b.val ∧ b * a.val⁻¹ ∈ L) ∧
      (Module.End.IsSemisimple a.val.val.toLin' → ∃ g : L, cj g.val a.val.val = F a.val.val)

lemma invspan {S : Submodule k (Mat k n)} {D : Submodule k (Fin n → k)}
    {u : Set (Mat k n)} (sp : Submodule.span k u = S)
    (hw : ∀ x ∈ u, invS (F x) D) (x : Mat k n) (hx : x ∈ S) : invS (F x) D := by
  rw [← sp] at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hw x h
  | zero => intro v _;rw [map_zero,Matrix.zero_mulVec];exact D.zero_mem
  | add x y _ _ ix iy =>
    intro v hv;rw [map_add,Matrix.add_mulVec];exact D.add_mem (ix v hv) (iy v hv)
  | smul a x _ ix =>
    intro v hv;rw [map_smul,Matrix.smul_mulVec];exact D.smul_mem a (ix v hv)

set_option maxHeartbeats 1500000 in
lemma project (lc : Closed L) (he : Closed H) (hr : Red H)
    (le : L ≤ H) (hn : (L.subgroupOf H).Normal) (hf : (L.subgroupOf H).FiniteIndex)
    (S : Subalgebra k (Mat k n)) (x : Fin m → H)
    (hi : LinearIndependent k (mat x)) (sp : Submodule.span k (Set.range (mat x)) = S.toSubmodule) :
    ∃ F, Project L H S F := by
  obtain ⟨B,hb,hm⟩ := ExcMinimal.maximal (mat x) L
  obtain ⟨y,rfl⟩ := ExcMinimal.lift he le hb
  obtain ⟨F,e⟩ := interp hi (mat y)
  have p (a : Mat k n) (ha : a ∈ S) : Rep L (mat x) (mat y) a (F a) :=
    repF L e (by rw [sp];exact ha)
  refine ⟨F,(p _ S.one_mem).uniq hb (Rep.one ..),fun a ha b hb' =>
    (p _ (S.mul_mem ha hb')).uniq hb ((p _ ha).mul (p _ hb')),?_,?_⟩
  · obtain ⟨q,hq,hp⟩ := OCB.main OrbitChev.prin k n m H he y L le lc
    have good := Assemble1183.all AscGlue.ascent k n m H he hr y L le hn hf lc
      (ExcMinimal.orbitClosed L (mat y) hm q hq hp)
    intro D hd
    obtain ⟨U,hu,uc⟩ := Crit1197.split (mat y) good D (fun i => by
      rw [← e]
      exact hd _ (show mat x i ∈ S.toSubmodule from by rw [←sp];exact Submodule.subset_span (Set.mem_range_self _)))
    refine ⟨U,invspan sp ?_,uc⟩
    rintro _ ⟨i,rfl⟩
    rw [e]
    exact hu i
  · intro a ha
    have z := p _ ha
    have hu := z.unit (a:=a.val) hb
    refine ⟨⟨hu.unit,rfl,Rep.coset hb lc ?_ z⟩,fun hs => z.conj hb lc he hr le hn hf a hs⟩
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer le).mp hn a.property

variable {S : Subalgebra k (Mat k n)}
lemma Project.powers (p : Project L H S F) (x : Mat k n) (hx : x ∈ S) (a : ℕ) :
    F (x^a) = (F x)^a := by
  induction a with
  | zero => rw [pow_zero,pow_zero,p.1]
  | succ a ih => rw [pow_succ,p.2.1 _ (S.pow_mem hx a) _ hx,ih,pow_succ]

def Part (L : Subgroup (Mat k n)ˣ) (x : Mat k n) (s : (Mat k n)ˣ) :=
  Module.End.IsSemisimple s.val.toLin' ∧
    ∃ u : L, IsNilpotent (u.val.val - 1) ∧ Commute s u.val ∧ x = (s*u.val).val

lemma semConj (s a : (Mat k n)ˣ) (h : Module.End.IsSemisimple s.val.toLin') :
    Module.End.IsSemisimple (a*s*a⁻¹).val.toLin' := by
  obtain ⟨b,hb⟩ := (TJ.diag_iff _).mpr h
  apply (TJ.diag_iff _).mp
  refine ⟨b*a⁻¹,fun i j ij => ?_⟩
  have e : b*a⁻¹ * (a*s*a⁻¹) * (b*a⁻¹)⁻¹ = b*s*b⁻¹ := by group
  rw [show (b*a⁻¹).val * (a*s*a⁻¹).val * (b*a⁻¹).inv = (b*s*b⁻¹).val from congrArg Units.val e]
  exact hb i j ij

set_option maxHeartbeats 1200000 in
lemma jordan (lc : Closed L) (he : Closed H)
    (hn : (L.subgroupOf H).Normal) (hf : (L.subgroupOf H).FiniteIndex)
    (p : Project L H S F) (x : H) (hx : x.val.val ∈ S) :
    ∃ s : H, Part L x.val.val s.val ∧
      ∃ a : L, Part L (F x.val.val) (a.val * s.val * a.val⁻¹) := by
  obtain ⟨s,u,hc,xe,hs,hu,hv⟩ :=
    Conjectures.LanglandsBridges.BridgeCyclicJordanEnvelope k n x.val
  have cv (z : (Mat k n)ˣ) (a b : ℤ) (ze : z = s^a * u^b) :
      ∀ f : R k n, (∀ r : ℕ, eval (ent (x.val^r).val) f = 0) → eval (ent z.val) f = 0 := by
    intro f hr
    rw [ze]
    let j : I2 n → Bool × I2 n := fun t => (true,t)
    dsimp only at hv
    have t := hv (rename j f) (fun r => by rw [eval_rename];exact hr r) a b
    rw [eval_rename] at t
    exact t
  have se := cv s 1 0 (by simp)
  have ue := cv u 0 1 (by simp)
  have sH := he s fun f hf => se f fun r => hf (x^r)
  have uH := he u fun f hf => ue f fun r => hf (x^r)
  have sS : s.val ∈ S := subclosed S.toSubmodule fun f hf =>
    se f fun r => hf _ (by rw [Units.val_pow_eq_pow_val];exact S.pow_mem hx r)
  have uS : u.val ∈ S := subclosed S.toSubmodule fun f hf =>
    ue f fun r => hf _ (by rw [Units.val_pow_eq_pow_val];exact S.pow_mem hx r)
  have uL := unip_mem lc hn hf ⟨u,uH⟩ hu
  obtain ⟨a,ha⟩ := (p.2.2.2 ⟨s,sH⟩ sS).2 hs
  let t : (Mat k n)ˣ := a.val*s*a.val⁻¹
  change t.val = F s.val at ha
  obtain ⟨v,ev,vl⟩ := (p.2.2.2 ⟨u,uH⟩ uS).1
  change F u.val = v.val at ev
  have vL : v ∈ L := by simpa using L.mul_mem vl uL
  have vu : IsNilpotent (v.val-1) := by
    refine ⟨n,?_⟩
    have q := congrArg F (TJ.nilpow hu)
    rw [p.powers _ (S.sub_mem uS S.one_mem),map_sub,ev,p.1,map_zero] at q
    exact q
  have cv' : Commute t v := by
    apply Units.ext
    change t.val * v.val = v.val * t.val
    rw [ha,←ev,←p.2.1 _ sS _ uS,←p.2.1 _ uS _ sS,hc.units_val.eq]
  refine ⟨⟨s,sH⟩,⟨hs,⟨u,uL⟩,hu,hc,congrArg Units.val xe⟩,a,
    semConj s a.val hs,⟨v,vL⟩,vu,cv',?_⟩
  change F x.val.val = (t*v).val
  rw [xe,Units.val_mul,p.2.1 _ sS _ uS,←ha,ev,Units.val_mul]
  rfl
def Has (L : Subgroup (Mat k n)ˣ) (x t : Mat k n) :=
  ∃ a b : L, let s := cj a.val t
    (b.val.val-1)^n = 0 ∧ b.val.val * s = s * b.val.val ∧ x = b.val.val * s

lemma cjc (a b : (Mat k n)ˣ) (t : Mat k n) : cj (a*b) t = cj a (cj b t) := by
  change a.val * b.val * t * (b.inv*a.inv) = a.val * (b.val*t*b.inv) * a.inv
  simp only [mul_assoc]

lemma uncj (a : (Mat k n)ˣ) (t : Mat k n) : cj a⁻¹ (cj a t) = t := by
  rw [←cjc,inv_mul_cancel];simp [cj]

lemma partHas {s : (Mat k n)ˣ} {t : Mat k n} (h : Part L x s)
    (ht : IsUnit t → Module.End.IsSemisimple t.toLin') :
    Has L x t ↔ ∃ a : L, s.val = cj a.val t := by
  obtain ⟨hs,u,hu,hc,e⟩ := h
  constructor
  · rintro ⟨a,b,hb,cb,eb⟩
    have it : IsUnit (cj a.val t) := by
      let v := b.val⁻¹ * (s*u.val)
      have ve : v.val = cj a.val t := by
        change b.val.inv * (s*u.val).val = _
        rw [← e,eb,←mul_assoc,b.val.inv_val,one_mul]
      rw [←ve];exact v.isUnit
    have uu : IsUnit t := by
      rw [←uncj a.val t]
      exact (a.val⁻¹.isUnit.mul it).mul a.val.isUnit
    obtain ⟨d,rfl⟩ := uu
    let w := a.val*d*a.val⁻¹
    have cw : Commute w b.val := Units.ext cb.symm
    have z : s*u.val = w*b.val := by
      rw [cw.eq]
      exact Units.ext (e.symm.trans eb)
    have q := FDJordan.unique hc hs hu cw (semConj d a.val (ht d.isUnit)) ⟨n,hb⟩ z
    exact ⟨a,congrArg Units.val q.1⟩
  · rintro ⟨a,ha⟩
    refine ⟨a,u,TJ.nilpow hu,?_,?_⟩
    · change u.val.val * cj a.val t = cj a.val t * u.val.val
      rw [←ha,hc.units_val.eq]
    · change x = u.val.val * cj a.val t
      rw [←ha,e,hc.eq,Units.val_mul]

lemma bothHas {s : (Mat k n)ˣ} {a : L} (h : Part L x s) (h' : Part L y (a.val*s*a.val⁻¹))
    (t : Mat k n) (ht : IsUnit t → Module.End.IsSemisimple t.toLin') :
    Has L x t ↔ Has L y t := by
  rw [partHas h ht,partHas h' ht]
  change (∃ b : L, s.val = cj b.val t) ↔ ∃ b : L, cj a.val s.val = cj b.val t
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨a*b,by rw [hb,Subgroup.coe_mul,cjc]⟩
  · rintro ⟨b,hb⟩
    exact ⟨a⁻¹*b,by rw [Subgroup.coe_mul,Subgroup.coe_inv,cjc,←hb,uncj]⟩

lemma twistHas (L : Subgroup (Mat k n)ˣ) (P : (Mat k n)ˣ) (x t : Mat k n) :
    (∃ a b : L, let s := a.val.val * t * cj P a.val.inv
      (b.val.val-1)^n = 0 ∧ b.val.val * s = s * cj P b.val.val ∧ x = b.val.val * s) ↔
    Has L (x*P.val) (t*P.val) := by
  have tran (M : Mat k n) : cj P M * P.val = P.val*M := by
    rw [cj,mul_assoc _ P.inv,P.inv_val,mul_one]
  have mt (a b : Mat k n) : a = b ↔ a*P.val = b*P.val := by
    exact ⟨fun e => by rw [e],fun e => by simpa only [mul_assoc,P.val_inv,mul_one] using congrArg (· * P.inv) e⟩
  unfold Has
  apply exists_congr;intro a
  apply exists_congr;intro b
  let z := a.val.val*t*cj P a.val.inv
  have ze : z*P.val = cj a.val (t*P.val) := by
    rw [show z = _ from rfl,mul_assoc _ (cj P a.val.inv),tran,cj]
    simp only [mul_assoc]
  apply and_congr_right;intro _
  change b.val.val*z = z*cj P b.val.val ∧ x = b.val.val*z ↔ _
  rw [mt (b.val.val*z),mt x,mul_assoc b.val.val z,ze,mul_assoc z,tran,←mul_assoc z,ze]

variable {G : Type} [Group G]

lemma projG (lc : Closed L) (he : Closed H) (hr : Red H)
    (le : L ≤ H) (hn : (L.subgroupOf H).Normal) (hf : (L.subgroupOf H).FiniteIndex)
    (r : G →* H) :
    ∃ (S : Subalgebra k (Mat k n)) (F : Lin k n), Project L H S F ∧
       Submodule.span k (Set.range fun g => (r g).val.val) = S.toSubmodule := by
  let φ := (Units.coeHom (Mat k n)).comp (H.subtype.comp r)
  let S := Algebra.adjoin k (Set.range φ)
  have e : Submodule.span k (Set.range φ) = S.toSubmodule := by
    rw [show S = _ from rfl,Algebra.adjoin_eq_span]
    exact congrArg (fun M : Submonoid (Mat k n) => Submodule.span k (M : Set (Mat k n)))
      (Submonoid.closure_eq (MonoidHom.mrange φ)).symm
  obtain ⟨f,hf',hs,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range φ)
  choose u hu using hf'
  have eq : mat (fun i => r (u i)) = f := funext hu
  rw [←eq] at hi hs
  obtain ⟨F,p⟩ := project lc he hr le hn hf S _ hi (hs.trans e)
  exact ⟨S,F,p,e⟩

lemma splitG (r : G →* H) (N : Subgroup G) (hn : N.Normal) (p : Project L H S F)
    (sp : Submodule.span k (Set.range fun g => (r g).val.val) = S.toSubmodule)
    (D : Submodule k (Fin n → k)) (hd : ∀ g ∈ N, invS (F (r g).val.val) D) :
    ∃ U, (∀ g ∈ N, invS (F (r g).val.val) U) ∧ IsCompl D U := by
  have hr (g : G) : (r g).val.val ∈ S :=
    show _ ∈ S.toSubmodule from sp ▸ Submodule.subset_span (Set.mem_range_self g)
  let f : G →* Mat k n :=
    { toFun := fun g => F (r g).val.val
      map_one' := by rw [map_one,Subgroup.coe_one,Units.val_one,p.1]
      map_mul' := fun a b => by rw [map_mul,Subgroup.coe_mul,Units.val_mul,p.2.1 _ (hr _) _ (hr _)] }
  let T : G →* Module.End k (Fin n → k) := Matrix.toLinAlgEquiv'.toMonoidHom.comp f
  have hall : Exc1198.splitOn T ⊤ := by
    intro W _ hw
    obtain ⟨U,hu,hc⟩ := p.2.2.1 W (invspan sp (by rintro _ ⟨g,rfl⟩;exact hw g))
    exact ⟨U,fun g => hu _ (hr g),hc.disjoint,hc.sup_eq_top⟩
  obtain ⟨U,hu,hv,hw⟩ := Exc1198.clifford T N hn (U:=⊤) (fun _ _ _ => Submodule.mem_top)
    hall D le_top (fun g => hd g.val g.property)
  exact ⟨U,fun g hg => hu ⟨g,hg⟩,hv,codisjoint_iff.mpr hw⟩

lemma semTorsion (a : (Mat k n)ˣ) (h : IsOfFinOrder a) :
    Module.End.IsSemisimple a.val.toLin' := by
  obtain ⟨m,hm,he⟩ := h.exists_pow_eq_one
  refine FDJordan.ssroot n m a hm.ne' ?_
  rw [he,←TJ.diag_iff]
  exact ⟨1,fun i j hij => by simp [Matrix.one_apply,hij]⟩

lemma rmP (P : (Mat k n)ˣ) (x y z : Mat k n) :
    z = x*cj P y ↔ z*P.val = x*P.val*y := by
  have e : x*cj P y*P.val = x*P.val*y := by
    rw [cj,mul_assoc x _ P.val,mul_assoc _ P.inv P.val,P.inv_val,mul_one,mul_assoc]
  rw [←e]
  exact ⟨fun h => by rw [h],fun h => by simpa only [mul_assoc,P.val_inv,mul_one] using congrArg (·*P.inv) h⟩

lemma coc (P : G →* (Mat k n)ˣ) (g h : G) (x y z : Mat k n) :
    z = x*cj (P g) y ↔ z*(P (g*h)).val = (x*(P g).val)*(y*(P h).val) := by
  rw [rmP,map_mul,Units.val_mul,← mul_assoc,← mul_assoc]
  refine ⟨fun e => by rw [e],fun e => ?_⟩
  simpa only [mul_assoc,(P h).val_inv,mul_one] using congrArg (·*(P h).inv) e

lemma diagonal (d : G →* Equiv.Perm (Fin n)) (g : G) (z : Fin n → k) :
    ∃ m : ℕ, 0 < m ∧ d (g^m) = 1 ∧
      ∃ b : (Mat k n)ˣ, ∀ i j : Fin n, i ≠ j →
        (b.val * ((List.range m).map fun a =>
          (Matrix.of fun r s => (Matrix.diagonal z) (d (g^a)⁻¹ r) (d (g^a)⁻¹ s))).prod * b.inv) i j = 0 := by
  let A := fun a : ℕ => Matrix.of fun r s => (Matrix.diagonal z) (d (g^a)⁻¹ r) (d (g^a)⁻¹ s)
  have h (m : ℕ) (i j : Fin n) (ij : i ≠ j) : ((List.range m).map A).prod i j = 0 := by
    induction m generalizing i j with
    | zero => simp [Matrix.one_apply,ij]
    | succ m ih =>
      rw [List.range_succ,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,Matrix.mul_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases e : i = a
      · subst a
        simp [A,Matrix.diagonal_apply,ij]
      · rw [ih i a e,zero_mul]
  exact ⟨_,orderOf_pos (d g),by rw [map_pow,pow_orderOf_eq_one],1,fun i j ij => by
    simpa only [Units.val_one,show (1 : (Mat k n)ˣ).inv = 1 from rfl,one_mul,mul_one] using h (orderOf (d g)) i j ij⟩

def nice (K : Type) [Field K] [Algebra K k] (U : Set G) (W : Subgroup G)
    [TopologicalSpace k] [TopologicalSpace G] (B : Subalgebra K k) (a : G → Mat k n) :=
  (∀ i j, ContinuousOn (fun x => a x i j) U) ∧ ∀ x ∈ W, ∀ i j, a x i j ∈ B

section Reg
variable {K : Type} [Field K] [Algebra K k] [Algebra.IsAlgebraic K k]
  [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace k] [IsTopologicalRing k]
  {W : Subgroup G} {U : Set G} {C₀ : Subalgebra K k}

lemma nice.mul {a b : G → Mat k n} (ha : nice K U W C₀ a) (hb : nice K U W C₀ b) :
    nice K U W C₀ (fun x => a x*b x) := by
  constructor
  · intro i j
    simp only [Matrix.mul_apply]
    exact continuousOn_finsetSum _ fun z _ => (ha.1 _ z).mul (hb.1 z _)
  · intro x hx i j
    dsimp only
    rw [Matrix.mul_apply]
    exact C₀.sum_mem fun z _ => C₀.mul_mem (ha.2 x hx _ z) (hb.2 x hx z _)

lemma nice.lin {a : G → Mat k n} (ha : nice K U W C₀ a)
    (cf : ∀ i j r s, F (Matrix.single i j 1) r s ∈ C₀) :
    nice K U W C₀ (fun x => F (a x)) := by
  constructor
  · intro i j
    simp only [fun x => linformula F (a x),Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact continuousOn_finsetSum _ fun z _ => continuousOn_finsetSum _ fun w _ =>
      (ha.1 z w).mul continuousOn_const
  · intro x hx i j
    dsimp only
    rw [linformula]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact C₀.sum_mem fun z _ => C₀.sum_mem fun w _ => C₀.mul_mem (ha.2 x hx z w) (cf z w i j)

lemma niceP (d : G →* Equiv.Perm (Fin n)) (op : IsOpen (d.ker : Set G)) :
    nice K U W C₀ (fun x => (TJ.perm k d x).val) ∧
    nice K U W C₀ (fun x => (TJ.perm k d x).inv) := by
  have hd : IsLocallyConstant d := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have e : Continuous (fun y : G => x⁻¹*y) := continuous_const.mul continuous_id
    have mem := (op.preimage e).mem_nhds (x:=x) (show x⁻¹*x ∈ d.ker by simp)
    exact Filter.Eventually.mono mem (fun y hy => by
      change d (x⁻¹*y) = 1 at hy
      rw [map_mul,map_inv,inv_mul_eq_one] at hy;exact hy.symm)
  have pair (a : G → G) (hc : Continuous a) : nice K U W C₀ (fun x => (TJ.perm k d (a x)).val) := by
    constructor
    · intro i j
      simp only [TJ.perm_eq,Matrix.of_apply]
      exact ((hd.comp_continuous hc).comp (fun s => if i = s j then (1:k) else 0)).continuous.continuousOn
    · intro x _ i j
      dsimp only
      rw [TJ.perm_eq,Matrix.of_apply];split
      · exact C₀.one_mem
      · exact C₀.zero_mem
  exact ⟨pair id continuous_id, by have z := pair Inv.inv continuous_inv; simp only [map_inv] at z; exact z⟩

lemma regularity (d : G →* Equiv.Perm (Fin n)) (op : IsOpen (d.ker : Set G))
    (a b : G → Mat k n) (F : Lin k n)
    (ha : nice K U W C₀ a) (fd : FiniteDimensional K C₀) (uw : U ⊆ W)
    (eq : ∀ x ∈ W, b x * (TJ.perm k d x).val = F (a x * (TJ.perm k d x).val)) :
    ∃ D : Subalgebra K k, FiniteDimensional K D ∧ nice K U W D b := by
  let v := fun p : I2 n × I2 n => F (Matrix.single p.1.1 p.1.2 1) p.2.1 p.2.2
  let D := C₀ ⊔ Algebra.adjoin K (Set.range v)
  have fd' : Module.Finite K (Algebra.adjoin K (Set.range v)) :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range v) (fun x _ => (Algebra.IsAlgebraic.isIntegral (K:=K) (A:=k)).isIntegral x)
  have hD : nice K U W D a := ⟨ha.1,fun x hx i j => (le_sup_left : C₀ ≤ D) (ha.2 x hx i j)⟩
  have cf (i j r s : Fin n) : F (Matrix.single i j 1) r s ∈ D :=
    (le_sup_right : Algebra.adjoin K (Set.range v) ≤ D) (Algebra.subset_adjoin ⟨((i,j),r,s),rfl⟩)
  obtain ⟨hp,hp'⟩ := niceP (k:=k) (C₀:=D) (U:=U) (W:=W) d op
  have h := ((hD.mul hp).lin cf).mul hp'
  have ex (x : G) (hx : x ∈ W) : b x = F (a x * (TJ.perm k d x).val) * (TJ.perm k d x).inv := by
    rw [←eq x hx,mul_assoc,Units.val_inv,mul_one]
  refine ⟨D,Subalgebra.finite_sup _ _,fun i j => (h.1 i j).congr fun x hx => ?_,fun x hx i j => ?_⟩
  · exact congrArg (fun y => y i j) (ex x (uw hx))
  · rw [ex x hx];exact h.2 x hx i j
end Reg

lemma perNormal (d : G →* Equiv.Perm (Fin n)) (ha : ∀ g : G, ∀ x ∈ L, ∃ y ∈ L,
    y.val = cj (TJ.perm k d g) x.val) :
    (TJ.perm k d).range ≤ Subgroup.normalizer L := by
  let P := TJ.perm k d
  have h (g : G) (x : (Mat k n)ˣ) (hx : x ∈ L) : P g * x * (P g)⁻¹ ∈ L := by
    obtain ⟨y,hy,ye⟩ := ha g x hx
    rwa [←show y = P g * x * (P g)⁻¹ from Units.ext ye]
  rintro _ ⟨g,rfl⟩
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  refine ⟨h g x,fun he => ?_⟩
  have q := h g⁻¹ _ he
  change P g⁻¹ * (P g*x*(P g)⁻¹) * (P g⁻¹)⁻¹ ∈ L at q
  simpa [mul_assoc] using q

lemma perFin (d : G →* Equiv.Perm (Fin n)) : Finite (TJ.perm k d).range := by
  let a := (Matrix.permMatrixHom (n:=Fin n) (R:=k)).toHomUnits
  have e : Set.range (TJ.perm k d) ⊆ Set.range a := by
    rintro _ ⟨g,rfl⟩;exact ⟨d g,rfl⟩
  exact ((Set.finite_range a).subset e).to_subtype

lemma perOne (d : G →* Equiv.Perm (Fin n)) (g : G) (he : d g = 1) : TJ.perm k d g = 1 := by
  unfold TJ.perm
  rw [MonoidHom.comp_apply,he,map_one]

lemma makeC (r : G →* H) (ρ : G → L) (P : G →* (Mat k n)ˣ)
    (pr : Project L H S F) (hs : ∀ g, (r g).val.val ∈ S) (e : ∀ g, (r g).val = (ρ g).val * P g) :
    ∃ ψ : G → L, ∀ g, (ψ g).val.val * (P g).val = F (r g).val.val := by
  have h (g : G) : ∃ y : L, y.val.val * (P g).val = F (r g).val.val := by
    obtain ⟨b,hb,hm⟩ := (pr.2.2.2 (r g) (hs g)).1
    refine ⟨⟨_,L.mul_mem hm (ρ g).property⟩,?_⟩
    rw [hb]
    exact congrArg Units.val (show b * (r g).val⁻¹ * (ρ g).val * P g = b by rw [e];group)
  choose ψ hψ using h
  exact ⟨ψ,hψ⟩

lemma partRP (lc : Closed L) (he : Closed H)
    (hn : (L.subgroupOf H).Normal) (hf : (L.subgroupOf H).FiniteIndex)
    (p : Project L H S F) (x : H) (hx : x.val.val ∈ S)
    (a : L) (P : (Mat k n)ˣ) (eq : x.val = a.val * P) :
    ∃ t : L, Part L x.val.val (t.val * P) ∧
      ∃ b : L, Part L (F x.val.val) (b.val * (t.val * P) * b.val⁻¹) := by
  obtain ⟨s,h,q⟩ := jordan lc he hn hf p x hx
  obtain ⟨hs,u,hu,hc,ee⟩ := h
  have e : x.val = u.val*s.val := by rw [←hc.eq];exact Units.ext ee
  have et : (u⁻¹*a).val*P = s.val := by
    rw [Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,←eq,e,inv_mul_cancel_left]
  exact ⟨u⁻¹*a, by rw [et];exact ⟨hs,u,hu,hc,ee⟩,by rw [et];exact q⟩

end TwW
end
open TwW
set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4TwistedWeilCompleteSemisimplification : (by
  classical
  exact
    ∀ (l n : ℕ) [Fact l.Prime] (k Γ : Type)
      [NormedField k] [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k]
      [IsAlgClosed k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      (W : Subgroup Γ) (geom : Set Γ),
    let I := Fin n
    let M := Matrix I I k
    let Z := Bool × I × I
    let coord := fun (a b : M) (i : Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    ∀ (L : Subgroup Mˣ) (d : Γ →* Equiv.Perm I) (ρ : Γ → L),
    let van := fun f : MvPolynomial Z k =>
      ∀ g ∈ L, MvPolynomial.eval (coord g.val g.inv) f = 0
    let act := fun (g : Γ) (a : M) => Matrix.of fun i j => a (d g⁻¹ i) (d g⁻¹ j)
    let cocycle := fun ξ : Γ → L =>
      ∀ g ∈ W, ∀ h ∈ W, (ξ (g*h)).val.val = (ξ g).val.val * act g (ξ h).val.val
    let geometric := fun ξ : Γ → L => ∀ i j,
      ContinuousOn (fun g => (ξ g).val.val i j) geom
    let defined := fun ξ : Γ → L => ∃ A : Subalgebra (Padic l) k,
      FiniteDimensional (Padic l) A ∧ ∀ g ∈ W, ∀ i j, (ξ g).val.val i j ∈ A
    let stable := fun (ξ : Γ → L) (Y : Submodule k (I → k)) =>
      ∀ g ∈ W, d g = 1 → ∀ x ∈ Y, (ξ g).val.val.mulVec x ∈ Y
    let ss := fun x : M => ∃ b : Mˣ, ∀ i j, i ≠ j → (b.val * x * b.inv) i j = 0
    let norm := fun (g : Γ) (m : ℕ) (x : M) =>
      ((List.range m).map fun i => act (g^i) x).prod
    let twistSS := fun (g : Γ) (x : M) => ∃ m : ℕ, 0 < m ∧ d (g^m) = 1 ∧ ss (norm g m x)
    let has := fun (g : Γ) (x : L) (t : M) =>
      ∃ a b : L,
        let s := a.val.val * t * act g a.val.inv
        (b.val.val - 1)^n = 0 ∧ b.val.val*s = s*act g b.val.val ∧ x.val.val = b.val.val*s
    0 < n → geom ⊆ (W : Set Γ) → IsOpen (d.ker : Set Γ) →
    (∀ f h, van (f*h) → van f ∨ van h) →
    (∀ g : Mˣ, (∀ f, van f → MvPolynomial.eval (coord g.val g.inv) f = 0) → g ∈ L) →
    (∀ N : Subgroup L, N.Normal → (∀ g ∈ N, (g.val.val - 1)^n = 0) → N = ⊥) →
    (∀ g : Γ, ∀ x ∈ L, ∃ y ∈ L, y.val = act g x.val) →
    cocycle ρ → geometric ρ → defined ρ →
    ∃ ψ : Γ → L, cocycle ψ ∧ geometric ψ ∧ defined ψ ∧
      (∀ Y, stable ψ Y → ∃ Y', stable ψ Y' ∧ IsCompl Y Y') ∧
      (∀ g ∈ W, d g = 1 →
        (ρ g = 1 → ψ g = 1) ∧ (IsOfFinOrder (ρ g) → (ψ g = 1 ↔ ρ g = 1))) ∧
      ∀ g ∈ W,
        (∃ t : L, twistSS g t.val.val ∧ has g (ρ g) t.val.val ∧ has g (ψ g) t.val.val) ∧
        (∀ t : M, twistSS g t → (has g (ρ g) t ↔ has g (ψ g) t)) ∧
        ∀ z : I → k, twistSS g (Matrix.diagonal z) ∧
          (has g (ρ g) (Matrix.diagonal z) ↔ has g (ψ g) (Matrix.diagonal z))) := by
  classical
  intro l n _ k Γ _ _ _ _ _ _ _ W geom I M Z coord L d ρ van act cocycle geometric defined stable ss norm twistSS has hn uw op _ lc rl ha co ge de
  haveI : CharZero k := ⟨fun a b hab => Nat.cast_injective (R:=Padic l) ((algebraMap (Padic l) k).injective (by simpa using hab))⟩
  let P := TJ.perm k d
  have ac (g : Γ) (x : M) : act g x = cj (P g) x := (TJ.permAct d g x).symm
  have lc' : Closed L := closedL lc
  have lr : Red L := fun N h z => rl N h fun u hu => TJ.nilpow (z ⟨u,hu⟩)
  let H := P.range ⊔ L
  have nc : P.range ≤ Subgroup.normalizer (L : Set Mˣ) :=
    perNormal d (by intro g x hx;rw [←ac];exact ha g x hx)
  haveI : Finite P.range := perFin d
  have le : L ≤ H := le_sup_right
  have no : (L.subgroupOf H).Normal := Subgroup.normal_subgroupOf_sup_of_le_normalizer nc
  have fi' : (L.subgroupOf H).FiniteIndex := fi nc
  have he : Closed H := closedH nc lc'
  have hr : Red H := redH lc' le no fi' lr
  let r₀ : W → H := fun x => ⟨(ρ x.val).val * P x.val,
    H.mul_mem (le (ρ x.val).property) ((le_sup_left : P.range ≤ H) ⟨x.val,rfl⟩)⟩
  have rm (g h : W) : r₀ (g*h) = r₀ g*r₀ h := by
    apply Subtype.ext
    apply Units.ext
    exact (coc P g.val h.val _ _ _).mp ((co g.val g.property h.val h.property).trans
      (by rw [ac]))
  let r := MonoidHom.mk' r₀ rm
  have re (g : W) : (r g).val = (ρ g.val).val * P g.val := rfl
  obtain ⟨S,F,p,sp⟩ := projG lc' he hr le no fi' r
  have hs (g : W) : (r g).val.val ∈ S := by
    change _ ∈ S.toSubmodule
    rw [←sp]
    exact Submodule.subset_span (Set.mem_range_self g)
  obtain ⟨ψ₀,eq₀⟩ := makeC r (fun g => ρ g.val) (P.comp W.subtype) p hs re
  let ψ := fun g : Γ => if h : g ∈ W then ψ₀ ⟨g,h⟩ else 1
  have eq (g : Γ) (hg : g ∈ W) : (ψ g).val.val*(P g).val = F (r ⟨g,hg⟩).val.val := by
    rw [show ψ g = ψ₀ ⟨g,hg⟩ from dif_pos hg]
    exact eq₀ ⟨g,hg⟩
  obtain ⟨A,fd,hA⟩ := de
  obtain ⟨D,df,dg,dh⟩ := regularity (W:=W) (U:=geom) (C₀:=A) d op
    (fun g => (ρ g).val.val) (fun g => (ψ g).val.val) F ⟨ge,hA⟩ fd uw eq
  have ec (g : W) (hd : d g.val = 1) : (ψ g.val).val.val = F (r g).val.val := by
    have h := eq g.val g.property
    rw [show P g.val = 1 from perOne d _ hd,Units.val_one,mul_one] at h
    exact h
  refine ⟨ψ,?_,dg,⟨D,df,dh⟩,?_,?_,?_⟩
  · intro g hg h hh
    rw [ac,coc,eq _ (W.mul_mem hg hh),eq _ hg,eq _ hh]
    change F (r ((⟨g,hg⟩ : W) * ⟨h,hh⟩)).val.val = _
    rw [map_mul,Subgroup.coe_mul,Units.val_mul,p.2.1 _ (hs _) _ (hs _)]
  · intro Y hy
    let N := (d.comp W.subtype).ker
    obtain ⟨U,hu,huc⟩ := splitG r N (by infer_instance) p sp Y
      (fun g h => by rw [←ec g h];exact hy _ g.property h)
    refine ⟨U,fun g hg he' => ?_,huc⟩
    rw [ec (⟨g,hg⟩ : W) he']
    exact hu ⟨g,hg⟩ he'
  · intro g hg hd
    let w : W := ⟨g,hg⟩
    have eg : (r w).val = (ρ g).val := by
      rw [re,show P w.val = 1 from perOne d _ hd,mul_one]
    have f : (ψ g).val.val = F (ρ g).val.val := by
      have e := ec w hd;rw [eg] at e;exact e
    have one (h : ρ g = 1) : ψ g = 1 := by
      apply Subtype.ext
      apply Units.ext
      rw [f,h,Subgroup.coe_one,Units.val_one,p.1]
    refine ⟨one,fun h => ⟨fun v => ?_,one⟩⟩
    have t : IsOfFinOrder (r w).val := by
      obtain ⟨m,hm,he⟩ := h.exists_pow_eq_one
      rw [eg,isOfFinOrder_iff_pow_eq_one]
      exact ⟨m,hm,by rw [←Subgroup.coe_pow,he,Subgroup.coe_one]⟩
    obtain ⟨a,ea⟩ := (p.2.2.2 (r w) (hs w)).2 (semTorsion _ t)
    rw [eg,←f,v,Subgroup.coe_one,Units.val_one] at ea
    apply Subtype.ext
    apply Units.ext
    rw [←uncj a.val (ρ g).val.val,ea]
    simp [cj]
  · intro g hg
    let w : W := ⟨g,hg⟩
    obtain ⟨s,sh,a,ah⟩ := partRP lc' he no fi' p (r w) (hs w) (ρ g) (P g) (re w)
    have eqh (u : L) (t : M) : has g u t ↔ Has L (u.val.val*(P g).val) (t*(P g).val) := by
      unfold has
      simp only [ac]
      exact twistHas L _ _ _
    have su (x : Mˣ) : twistSS g x.val ↔ Module.End.IsSemisimple (x.val*(P g).val).toLin' := by
      rw [show (P g).val = _ from TJ.perm_eq k d g]
      exact (TJ.properties k Γ n d g x).1
    have zip (t : M) (ht : twistSS g t) : has g (ρ g) t ↔ has g (ψ g) t := by
      rw [eqh,eqh,eq _ hg]
      apply bothHas sh ah
      intro hu
      obtain ⟨b,rfl⟩ := isUnit_of_mul_isUnit_left hu
      exact (su b).mp ht
    have ts := (su s.val).mpr sh.1
    have rs : has g (ρ g) s.val.val := by
      rw [eqh]
      apply (partHas sh (t:=(s.val * P g).val) (fun _ => sh.1)).mpr
      exact ⟨1,by simp [cj]⟩
    exact ⟨⟨s,ts,rs,(zip _ ts).mp rs⟩,zip,fun z => ⟨diagonal d g z,zip _ (diagonal d g z)⟩⟩
