import Mathlib
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Coroots
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Instability
open Filter Topology
namespace TcV
noncomputable section
abbrev X (r : ℕ) := Fin r → ℤ
abbrev Mat (n : ℕ) (k : Type) := Matrix (Fin n) (Fin n) k
abbrev Z (n : ℕ) := Bool × Fin n × Fin n
variable {k B : Type} [Field k] {n r : ℕ}
def pair (a b : X r) := ∑ i,a i * b i
def ev {A : Type} [CommGroup A] (t : Fin r → A) (x : X r) := ∏ i,t i ^ x i
def T (w : Fin n → X r) (t : Fin r → kˣ) : Mat n k :=
  Matrix.diagonal fun i => (ev t (w i)).val
def pt {B : Type} (a b : Mat n B) (i : Z n) :=
  if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
def van (G : Subgroup (Mat n k)ˣ) (f : MvPolynomial (Z n) k) :=
  ∀ g ∈ G, MvPolynomial.eval (pt g.val g.inv) f = 0
def pin (G : Subgroup (Mat n k)ˣ) (w : Fin n → X r) (a : X r) (t : Mat n k) :=
  t ≠ 0 ∧ (∀ i j,t i j ≠ 0 → w i - w j = a) ∧
  ∀ f : MvPolynomial (Z n) k, van G f →
    (MvPolynomial.eval₂ (Polynomial.C : k →+* Polynomial k)
     (fun i => Polynomial.C (pt (1:Mat n k) 1 i) +
      Polynomial.X * Polynomial.C (pt t (-t) i)) f).coeff 1 = 0
def Span (w : Fin n → X r) :=
  ∀ a : X r, ∃ e : Fin n → ℤ, ∀ j, a j = ∑ i,e i * w i j
def Model (G : Subgroup (Mat n k)ˣ) (w : Fin n → X r) :=
    (∀ f h,van G (f*h) → van G f ∨ van G h) ∧
    (∀ g : (Mat n k)ˣ,(∀ f,van G f → MvPolynomial.eval (pt g.val g.inv) f=0) → g∈G) ∧
    (∀ N : Subgroup G,N.Normal → (∀ g∈N,(g.val.val-1)^n=0) → N=⊥) ∧
    Span w ∧
    (∀ t : Fin r → kˣ, ∃ g∈G,g.val=T w t) ∧
    (∀ g∈G,(∀ t : Fin r → kˣ, Commute g.val (T w t)) → ∃ t,g.val=T w t) ∧
    (∀ a b : X r,(a,b) ∈ (∅ : Finset (X r × X r)) ↔
      (a≠0 ∧ ∃ A,pin G w a A) ∧ pair a b = 2 ∧
        ∃ g∈G,∀ t : Fin r → kˣ,g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i))
variable {G : Subgroup (Mat n k)ˣ} {w : Fin n → X r}

section Red
open LiuWeyl
def pts (G : Subgroup (Mat n k)ˣ) : Set (Mat n k) := {x | ∃ g ∈ G,g.val = x}
lemma un_inv (x : (Mat n k)ˣ) : x.val⁻¹ = x.inv := Matrix.inv_eq_right_inv x.val_inv
lemma gd (G : Subgroup (Mat n k)ˣ) : WY.GroupData (pts G) := by
  refine ⟨⟨1,G.one_mem,rfl⟩,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  refine ⟨g.isUnit,⟨g⁻¹,G.inv_mem hg,(un_inv _).symm⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,G.mul_mem hg hx,rfl⟩

def up : WG.P k n →ₐ[k] MvPolynomial (Z n) k :=
  MvPolynomial.rename (fun i => (true,i))
lemma van_up (f : WG.P k n) : van G (up f) ↔ WG.zero (pts G) f := by
  have h (x : (Mat n k)ˣ) : MvPolynomial.eval (pt x.val x.inv) (up f) =
      MvPolynomial.eval (WG.coords x.val) f := MvPolynomial.eval_rename _ _ _
  constructor
  · rintro he _ ⟨x,hx,rfl⟩
    exact (h x).symm.trans (he x hx)
  · intro he x hx
    exact (h x).trans (he _ ⟨x,hx,rfl⟩)
lemma Model.irr (h : Model G w) : WG.irred (pts G) := by
  intro f g hv
  have hh := (van_up _).mpr hv
  rw [map_mul] at hh
  exact (h.1 _ _ hh).imp (van_up _).mp (van_up _).mp

def pairEv [CommRing B] [Algebra k B] (x y : Mat n B) : MvPolynomial (Z n) k →ₐ[k] B :=
  MvPolynomial.aeval (pt x y)
lemma clearPair (f : MvPolynomial (Z n) k) :
    ∃ (d : ℕ) (q : WG.P k n), ∀ (B : Type) [CommRing B] [Algebra k B] (x : Mat n B),
      IsUnit x.det → WG.ev x q = x.det ^ d * pairEv x x⁻¹ f := by
  let Y := WG.genericMatrix k n
  have hdet {B : Type} [CommRing B] [Algebra k B] (x : Mat n B) :
      WG.ev x Y.det = x.det := by
    rw [AlgHom.map_det, WG.generic_eval]
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, MvPolynomial.C c, ?_⟩
    intro B _ _ x hx
    simp only [WG.ev,pairEv,MvPolynomial.aeval_C,pow_zero,one_mul]
  | add f g hf hg =>
    obtain ⟨d,q,hq⟩ := hf
    obtain ⟨m,r,hr⟩ := hg
    refine ⟨d+m, Y.det^m * q + Y.det^d * r, ?_⟩
    intro B _ _ x hx
    rw [map_add,map_mul,map_mul,map_pow,map_pow,hdet,hq _ x hx,hr _ x hx,pow_add,map_add]
    ring
  | mul_X f i hf =>
    obtain ⟨d,q,hq⟩ := hf
    by_cases hi : i.1 = true
    · refine ⟨d,q * MvPolynomial.X i.2,?_⟩
      intro B _ _ x hx
      rw [map_mul,hq _ x hx,map_mul,mul_assoc]
      simp [WG.ev,pairEv,pt,hi,WG.coords]
    refine ⟨d+1, q * Y.adjugate i.2.1 i.2.2, ?_⟩
    intro B _ _ x hx
    have hadj : x.adjugate = x.det • x⁻¹ := by
      rw [x.nonsing_inv_apply hx,smul_smul,mul_comm,hx.val_inv_mul,one_smul]
    have hij : WG.ev x (Y.adjugate i.2.1 i.2.2) = x.det * (x⁻¹ i.2.1 i.2.2) := by
      change (WG.ev x).mapMatrix Y.adjugate i.2.1 i.2.2 = _
      rw [AlgHom.map_adjugate,WG.generic_eval,hadj,Matrix.smul_apply,smul_eq_mul]
    have hx' : pairEv (k:=k) x x⁻¹ (MvPolynomial.X i) = x⁻¹ i.2.1 i.2.2 := by
      simp [pairEv,pt,hi]
    rw [map_mul,hq _ x hx,hij,map_mul,hx',pow_succ]
    ring

lemma vanPair [CommRing B] [Algebra k B] {x : Mat n B} (h : WG.point (pts G) x)
    (hu : IsUnit x) (f : MvPolynomial (Z n) k) (hf : van G f) : pairEv x x⁻¹ f = 0 := by
  obtain ⟨d,q,hq⟩ := clearPair f
  have hz : WG.zero (pts G) q := by
    rintro _ ⟨g,hg,rfl⟩
    rw [←WG.ev_self,hq _ _ ((gd G).det ⟨g,hg,rfl⟩),un_inv,pairEv,MvPolynomial.aeval_eq_eval,
      hf g hg,mul_zero]
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have he := h q hz
  rw [hq _ _ hd] at he
  exact (hd.pow d).mul_right_eq_zero.mp he

lemma Model.closed (h : Model G w) : WG.closed (pts G) := by
  intro x hx hp
  refine ⟨hx.unit,h.2.1 _ ?_,rfl⟩
  intro f hf
  have he := vanPair hp hx f hf
  rw [pairEv,MvPolynomial.aeval_eq_eval,←hx.unit_spec,un_inv] at he
  exact he
lemma pin_lie {t : Mat n k} (ht : WG.lie (pts G) t) (f : MvPolynomial (Z n) k) (hf : van G f) :
    (MvPolynomial.eval₂ (Polynomial.C : k →+* Polynomial k)
     (fun i => Polynomial.C (pt (1:Mat n k) 1 i) +
      Polynomial.X * Polynomial.C (pt t (-t) i)) f).coeff 1 = 0 := by
  have h := vanPair ((WG.lie_jet (gd G).one _).mp ht) (WG.firstJet_unit _) f hf
  rw [WG.firstJet_inverse] at h
  have e : (WG.jet k 2).comp (pairEv (k:=k) (WG.line t) (WG.line (-t))) =
      pairEv (WG.firstJet t) (WG.firstJet (-t)) := by
    ext i
    simp only [AlgHom.comp_apply,pairEv,MvPolynomial.aeval_X,pt,WG.firstJet,Matrix.map_apply]
    split <;> rfl
  rw [←e,AlgHom.comp_apply,WG.jet_zero,Polynomial.X_pow_dvd_iff] at h
  have hd : (fun i => Polynomial.C (pt (1:Mat n k) 1 i) +
      Polynomial.X * Polynomial.C (pt t (-t) i)) = pt (WG.line t) (WG.line (-t)) := by
    funext i
    simp only [pt,WG.line,Matrix.of_apply]
    split <;> rw [mul_comm Polynomial.X]
  rw [hd]
  exact h 1 (by decide)

lemma torus (h : Model G w) (x : Mat n k) (hx : WY.T (pts G) x) :
    ∃ t,x = T w t := by
  obtain ⟨⟨g,hg,rfl⟩,hd⟩ := hx
  apply h.2.2.2.2.2.1 g hg
  intro t
  rw [WY.diag_eq hd,T]
  change _ * _ = _ * _;simp only [Matrix.diagonal_mul_diagonal,mul_comm]
lemma maxt (h : Model G w) : WG.maxT (pts G) := by
  rintro _ ⟨g,hg,rfl⟩ hf
  obtain ⟨t,e⟩ := h.2.2.2.2.2.1 g hg (fun a => hf _ ⟨h.2.2.2.2.1 a,
    fun i j l => Matrix.diagonal_apply_ne _ l⟩)
  exact ⟨⟨g,hg,rfl⟩,by rw [e];exact fun i j l => Matrix.diagonal_apply_ne _ l⟩
lemma is_co (h : Model G w) (s : Fin r) :
    WY.co (pts G) (fun i => w i s) := by
  intro c
  let u (j : Fin r) := if j=s then c else 1
  have he : T w u = WY.pt (fun i => w i s) c := by
    simp [T,ev,u,WY.pt,ite_pow]
  rw [←he]
  exact h.2.2.2.2.1 u
lemma torparam (h : Model G w) : WG.torusParam (pts G) := by
  intro x hx
  obtain ⟨t,rfl⟩ := torus h x hx
  refine ⟨r,t,fun j i => w i j, is_co h,fun i => ?_⟩
  rw [T,Matrix.diagonal_apply_eq]
  exact map_prod (Units.coeHom k) (fun j => t j ^ w i j) Finset.univ
lemma red (h : Model G w) : WC.Reductive (pts G) := by
  intro N hN
  let M : Subgroup G :=
    { carrier := {x | x.val.val ∈ N}
      one_mem' := N.one_mem
      mul_mem' := fun {a b} ha hb => N.mul_mem ha hb
      inv_mem' := fun {a} ha => by
        change a.val.inv ∈ N
        rw [←un_inv]
        exact (hN _ ha).2.1 }
  have hn : M.Normal := by
    constructor
    intro x hx y
    change y.val.val * x.val.val * y.val.inv ∈ N
    rw [←un_inv]
    exact (hN _ hx).2.2.2 _ ⟨y.val,y.property,rfl⟩
  have he := h.2.2.1 M hn (fun x hx => (hN _ hx).2.2.1)
  intro x hx
  obtain ⟨g,hg,rfl⟩ := (hN _ hx).1
  have hmem : (⟨g,hg⟩:G) ∈ M := hx
  rw [he,Subgroup.mem_bot] at hmem
  exact congrArg (fun y : G => y.val.val) hmem

def each (w : Fin n → X r) (e : Fin n → ℤ) : X r := ∑ i,e i • w i
lemma each_apply (w : Fin n → X r) (e : Fin n → ℤ) (j) : each w e j = ∑ i,e i * w i j := by
  simp [each,Finset.sum_apply,smul_eq_mul]
lemma Span.sum {w : Fin n → X r} (h : Span w) (m : X r) :
    ∃ e, m = each w e := by
  obtain ⟨e,he⟩ := h m
  exact ⟨e,funext fun j => (he j).trans (each_apply _ _ _).symm⟩

variable {C : Type} [CommGroup C]
lemma powers (t : C) (f : Fin n → ℤ) : ∏ i,t ^ f i = t ^ (∑ i,f i) := by
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih => rw [Finset.sum_insert his,Finset.prod_insert his,zpow_add,ih]
lemma ev_add (t : Fin r → C) (x y : X r) : ev t (x+y) = ev t x * ev t y := by
  simp [ev,zpow_add,Finset.prod_mul_distrib]
lemma ev_sub (t : Fin r → C) (x y : X r) : ev t (x-y) = ev t x / ev t y := by
  simp only [ev,Pi.sub_apply,zpow_sub,div_eq_mul_inv,Finset.prod_mul_distrib,Finset.prod_inv_distrib]
lemma ev_single (t : Fin r → C) (j : Fin r) : ev t (Pi.single j 1) = t j := by
  simp [ev,Pi.single_apply,ite_pow]
lemma ev_mul (t : Fin r → C) (d : ℤ) (x : X r) : ev t (d • x) = ev t x ^ d := by
  rw [ev,ev,←Finset.prod_zpow]
  apply Finset.prod_congr rfl
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,mul_comm,zpow_mul]
lemma ev_each (t : Fin r → C) (w : Fin n → X r) (e : Fin n → ℤ) :
    ev t (each w e) = ∏ i, ev t (w i) ^ e i := by
  unfold each
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp [ev]
  | @insert i s his ih => rw [Finset.sum_insert his,ev_add,ev_mul,ih,Finset.prod_insert his]
lemma Span.recover {w : Fin n → X r} (h : Span w) [Infinite k] {z : Fin n → ℤ} (hc : WY.co (pts G) z)
    (hm : Model G w) : ∃ b : X r,∀ i, pair (w i) b = z i := by
  choose e he using fun j => h.sum (Pi.single j 1)
  let b : X r := fun j => ∑ i,z i * e j i
  refine ⟨b,fun i => WY.zpow_eq_ext (k:=k) fun c => ?_⟩
  obtain ⟨t,ht⟩ := torus hm _ ⟨hc c,WY.pt_diag _ _⟩
  have h1 (j) : ev t (w j) = c ^ z j := by
    apply Units.ext
    simpa only [T,WY.pt,Matrix.diagonal_apply_eq] using
      congrArg (fun y : Mat n k => y j j) ht.symm
  have h2 (j) : t j = c ^ b j := by
    rw [←ev_single t j,he,ev_each]
    simp only [h1,b,powers,←zpow_mul]
  apply congrArg Units.val
  rw [←h1]
  simp only [ev,h2,←zpow_mul,pair,powers]
  simp only [mul_comm]
section Rank
variable [IsAlgClosed k] {x : Mat n k} {i j : Fin n}
lemma coroot (R : WY.RankLine (pts G) x i j) :
    ∃ v : Fin n → ℤ, WY.co (pts G) v ∧ v i - v j = 2 ∧
      ∀ a b, R.z a b ≠ 0 → ∀ u, WY.co (pts G) u → u b - u a = (u i - u j) * v b := by
  obtain ⟨b,q,hu,hh,he⟩ := R.factor
  choose v hv _ using R.coroot_coord hu hh he
  have hc : WY.co (pts G) v := by
    apply WG.co_sat R.group R.d_pos.ne'
    have eq : WG.wt i j R.w • v = R.w + -R.wr := by
      ext r
      rw [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.neg_apply,←sub_eq_add_neg,←hv]
    rw [eq]
    exact R.group.co_add R.cw (R.group.co_neg R.cwr)
  refine ⟨v,hc,?_,?_⟩
  · apply mul_left_cancel₀ R.d_pos.ne'
    rw [mul_sub,←hv,←hv]
    have h := R.wr_diff
    rw [WG.wt]
    omega
  · intro a b hn u hu
    let d := WG.wt i j R.w
    let c := u i - u j
    let s := d • u + -(c • R.w)
    have hs : WY.co (pts G) s := R.group.co_add (R.group.co_zsmul _ hu)
      (R.group.co_neg (R.group.co_zsmul _ R.cw))
    have h0 : s i = s j := by
      simp only [s,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,d,c,WG.wt];ring
    have h1 : s a = s b := by
      by_contra h'
      exact hn (R.z_fix s ⟨hs,h0⟩ a b h')
    simp only [s,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at h1
    have hz : R.w a = R.wr b := R.link hn ⟨R.w,R.cw⟩
    rw [hz] at h1
    apply mul_left_cancel₀ R.d_pos.ne'
    change d * (u b - u a) = d * (c * v b)
    linear_combination -h1 + c * hv b

lemma div_weight (t : Fin r → kˣ) (a b u : X r) :
    ev (fun i => t i / ev t a ^ b i) u = ev t u / ev t a ^ pair u b := by
  simp only [ev,div_zpow,Finset.prod_div_distrib,←zpow_mul,powers,pair]
  simp only [mul_comm]

lemma is_diag (h : Model G w) : ∀ g ∈ pts G, WY.diag g := by
  have hr := WG.rank_one_of_reductive (gd G) h.irr h.closed (red h) (torparam h) (maxt h)
  have hreg := WC.regular_central (gd G) h.irr h.closed (torparam h) (maxt h)
  have hb := WG.bruhat (gd G) h.irr h.closed (torparam h) (maxt h) hr
  apply WG.diag_of_lie (gd G) (torparam h) (maxt h) hreg hb
  intro y hy i j hij
  by_contra hne
  obtain ⟨x,hx,hp,hn⟩ := WY.onWeight_pick (gd G) hy hne
  obtain ⟨R⟩ := WY.rank_line (gd G) h.irr h.closed (torparam h) (maxt h) hr hx hp hij hn
  obtain ⟨v,hv,hd,ha⟩ := coroot R
  obtain ⟨b,hb⟩ := h.2.2.2.1.recover hv h
  let a := w i - w j
  have he : pair a b = 2 := by
    unfold a pair
    simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    rw [←hd,←hb,←hb];rfl
  have hn' : a ≠ 0 := by
    intro e
    simp [e,pair] at he
  have hpin : pin G w a x := by
    refine ⟨fun e => hn (by rw [e];rfl),?_,pin_lie hx⟩
    intro r s hs
    funext m
    exact hp r s hs _ (is_co h m)
  apply Finset.notMem_empty (a,b)
  refine (h.2.2.2.2.2.2 a b).mpr ⟨⟨hn',_,hpin⟩,he,?_⟩
  obtain ⟨g,hg,eg⟩ := R.norm.1
  refine ⟨g⁻¹,G.inv_mem hg,fun t => ?_⟩
  change g.inv * T w t * g.val = _
  let s := fun m => t m / ev t a ^ b m
  have eq : T w t * g.val = g.val * T w s := by
    ext l m
    rw [T,T,Matrix.diagonal_mul,Matrix.mul_diagonal,eg]
    by_cases hz : R.z l m = 0
    · rw [hz,zero_mul,mul_zero]
    have hw : w m - w l = v m • a := by
      funext o
      rw [Pi.smul_apply,smul_eq_mul,mul_comm]
      exact ha l m hz _ (is_co h o)
    have hw' : ev s (w m) = ev t (w l) := by
      rw [show ev s (w m) = _ from div_weight t a b _,hb,←ev_mul,←hw,ev_sub,div_div_cancel]
    rw [hw',mul_comm]
  rw [mul_assoc,eq,←mul_assoc,g.inv_val,one_mul]

lemma classification (h : Model G w) (x : (Mat n k)ˣ) :
    x ∈ G ↔ ∃ t,x.val = T w t := by
  constructor
  · intro hx
    exact torus h _ ⟨⟨x,hx,rfl⟩,is_diag h _ ⟨x,hx,rfl⟩⟩
  · rintro ⟨t,ht⟩
    obtain ⟨g,hg,e⟩ := h.2.2.2.2.1 t
    exact (Units.ext (e.trans ht.symm) : g = x) ▸ hg
end Rank
end Red
section Transfer
variable {p : ℕ} [Fact p.Prime] {A D : Type} [CommRing A] [CommRing D]
lemma separate (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    [IsDomain A] [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A]
    {x y : A} (h : ∀ f : A →+* k, f x = f y) : x = y := by
  letI : Algebra (ZMod p) k := ZMod.algebra _ _
  have hj : IsJacobsonRing A := isJacobsonRing_of_finiteType (A:=ZMod p)
  rw [←sub_eq_zero,←Ideal.mem_bot,←isJacobsonRing_iff_prime_eq.mp hj ⊥ (by infer_instance)]
  apply Ideal.mem_sInf.mpr
  intro I hI
  haveI : I.IsMaximal := hI.2
  letI := Ideal.Quotient.field I
  haveI := finite_of_finite_type_of_isJacobsonRing (ZMod p) (A ⧸ I)
  let g : (A ⧸ I) →ₐ[ZMod p] k := IsAlgClosed.lift
  rw [←Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
  exact g.injective (h (g.toRingHom.comp (Ideal.Quotient.mk I)))

def unitT (w : Fin n → X r) (t : Fin r → Aˣ) : (Mat n A)ˣ :=
  ⟨Matrix.diagonal fun i => (ev t (w i)).val, Matrix.diagonal fun i => (ev t (w i)).inv,
    by rw [Matrix.diagonal_mul_diagonal];simp, by rw [Matrix.diagonal_mul_diagonal];simp⟩
lemma unitT_val (w : Fin n → X r) (t : Fin r → kˣ) : (unitT w t).val = T w t := rfl
lemma unitT_diag (w : Fin n → X r) (t : Fin r → Aˣ) (i) :
    (unitT w t).val i i = (ev t (w i)).val := Matrix.diagonal_apply_eq _ _
def go (f : A →+* D) (g : (Mat n A)ˣ) : (Mat n D)ˣ :=
  Units.map f.mapMatrix.toMonoidHom g
def uu (f : A →+* D) := Units.map f.toMonoidHom
lemma uu_val (f : A →+* D) (x : Aˣ) : (uu f x).val = f x.val := rfl
lemma go_val (f : A →+* D) (g : (Mat n A)ˣ) (i j) : (go f g).val i j = f (g.val i j) := rfl
lemma go_inv (f : A →+* D) (g : (Mat n A)ˣ) (i j) : (go f g).inv i j = f (g.inv i j) := rfl
lemma go_unitT (f : A →+* D) (w : Fin n → X r) (t : Fin r → Aˣ) :
    go f (unitT w t) = unitT w (uu f ∘ t) := by
  apply Units.ext
  ext i j
  rw [go_val]
  simp only [unitT,Matrix.diagonal_apply,apply_ite f,map_zero,ev,Function.comp_apply,
    ←map_zpow,←map_prod,uu_val]
def Eqs (S : Set (MvPolynomial (Z n) ℤ)) (g : (Mat n A)ˣ) :=
  ∀ f ∈ S,MvPolynomial.eval₂ (Int.castRingHom A) (pt g.val g.inv) f = 0
variable {S : Set (MvPolynomial (Z n) ℤ)}
lemma evgo (f : A →+* D) (g : (Mat n A)ˣ) (P : MvPolynomial (Z n) ℤ) :
    f (MvPolynomial.eval₂ (Int.castRingHom A) (pt g.val g.inv) P) =
    MvPolynomial.eval₂ (Int.castRingHom D) (pt (go f g).val (go f g).inv) P := by
  rw [MvPolynomial.hom_eval₂,show f.comp (Int.castRingHom A) = Int.castRingHom D by ext i;simp]
  simp only [pt,apply_ite f,go_val,go_inv];rfl
lemma Eqs.go {g : (Mat n A)ˣ} (h : Eqs S g) (f : A →+* D) : Eqs S (go f g) := by
  intro P hp
  rw [←evgo,h P hp,map_zero]
lemma eq_back (f : A →+* D) (hf : Function.Injective f) {g : (Mat n A)ˣ}
    (h : Eqs S (go f g)) : Eqs S g := by
  intro P hp
  exact hf ((evgo f g P).trans ((h P hp).trans (map_zero f).symm))

lemma recover (hw : Span w) (t : Fin r → Aˣ)
    {j : Fin r} {e : Fin n → ℤ} (he : (Pi.single j 1 : X r) = each w e) :
    t j = ∏ i,ev t (w i) ^ e i := by rw [←ev_single t j,he,ev_each]
variable [CharP k p] [IsAlgClosed k] [IsDomain A]
  [Algebra (ZMod p) A] [Algebra.FiniteType (ZMod p) A]
lemma fg_torus (p : ℕ) [Fact p.Prime] [CharP k p] [Algebra (ZMod p) A]
    [Algebra.FiniteType (ZMod p) A] (h : Model G w) (he : ∀ g,g ∈ G ↔ Eqs S g)
    (g : (Mat n A)ˣ) : Eqs S g ↔ ∃ t : Fin r → Aˣ,g = unitT w t := by
  classical
  constructor
  · intro hg
    have hm (f : A →+* k) : ∃ t : Fin r → kˣ,go f g = unitT w t := by
      obtain ⟨t,ht⟩ := (classification h _).mp ((he _).mpr (hg.go f))
      exact ⟨t,Units.ext ht⟩
    choose u hu using hm
    have hi (i : Fin n) : g.val i i * g.inv i i = 1 := by
      apply separate p k
      intro f
      rw [map_mul,map_one,←go_val,←go_inv,hu,unitT_diag]
      simp only [unitT, Matrix.diagonal_apply_eq, Units.val_inv]
    let d (i : Fin n) : Aˣ := ⟨g.val i i,g.inv i i,hi i,(mul_comm _ _).trans (hi i)⟩
    have hd (i : Fin n) (f : A →+* k) : uu f (d i) = ev (u f) (w i) := by
      apply Units.ext
      change f (g.val i i) = _
      rw [←go_val,hu,unitT_diag]
    have hw := h.2.2.2.1
    choose e hE using fun j => hw.sum (Pi.single j 1)
    let t (j : Fin r) := ∏ i,d i ^ e j i
    have ht (f : A →+* k) : uu f ∘ t = u f := by
      funext j
      simp only [Function.comp_apply,t,map_prod,map_zpow,hd]
      exact (recover hw (u f) (hE j)).symm
    refine ⟨t,Units.ext ?_⟩
    ext i j
    apply separate p k
    intro f
    rw [←go_val,←go_val,hu,go_unitT,ht]
  · rintro ⟨t,rfl⟩ P hP
    apply separate p k
    intro f
    rw [evgo,map_zero,go_unitT]
    exact (he _).mp ((classification h _).mpr ⟨_,rfl⟩) _ hP

lemma lift_unit {R : Type} [Field R] [CharP R p] [Algebra (ZMod p) R] (g : (Mat n R)ˣ) :
    ∃ (A : Subalgebra (ZMod p) R),Algebra.FiniteType (ZMod p) A ∧
      ∃ y : (Mat n A)ˣ,go A.val.toRingHom y = g := by
  let U := Set.range (pt g.val g.inv)
  let A := Algebra.adjoin (ZMod p) U
  let f := A.val.toRingHom
  let x : Mat n A := Matrix.of fun i j => ⟨g.val i j,Algebra.subset_adjoin (s:=U) ⟨(true,i,j),rfl⟩⟩
  let y : Mat n A := Matrix.of fun i j => ⟨g.inv i j,Algebra.subset_adjoin (s:=U) ⟨(false,i,j),rfl⟩⟩
  have hx : f.mapMatrix x = g.val := rfl
  have hy : f.mapMatrix y = g.inv := rfl
  have inj : Function.Injective (f.mapMatrix (m:=Fin n)) :=
    Matrix.map_injective (show Function.Injective f from fun _ _ e => Subtype.ext e)
  have h1 : x*y = 1 := inj (by rw [map_mul,hx,hy,map_one,g.val_inv])
  have h2 : y*x = 1 := inj (by rw [map_mul,hx,hy,map_one,g.inv_val])
  exact ⟨A,Algebra.FiniteType.adjoin_of_finite (Set.finite_range _),⟨x,y,h1,h2⟩,Units.ext hx⟩
lemma lift_t {R : Type} [Field R] [Algebra (ZMod p) R] (t : Fin r → Rˣ) :
    ∃ (A : Subalgebra (ZMod p) R),Algebra.FiniteType (ZMod p) A ∧
      ∃ s : Fin r → Aˣ, uu A.val.toRingHom ∘ s = t := by
  let U := (Set.range fun j => (t j).val) ∪ (Set.range fun j => (t j).inv)
  let A := Algebra.adjoin (ZMod p) U
  let s (j : Fin r) : Aˣ :=
    ⟨⟨_,Algebra.subset_adjoin (s:=U) (Or.inl ⟨j,rfl⟩)⟩,
     ⟨_,Algebra.subset_adjoin (s:=U) (Or.inr ⟨j,rfl⟩)⟩,Subtype.ext (t j).val_inv,
     Subtype.ext (t j).inv_val⟩
  exact ⟨A,Algebra.FiniteType.adjoin_of_finite ((Set.finite_range _).union (Set.finite_range _)),s,
    funext fun i => Units.ext rfl⟩

lemma transfer [CharP k p] (h : Model G w) (he : ∀ g,g∈G ↔ Eqs S g)
    {R : Type} [Field R] (g : (Mat n R)ˣ) (hr : ringChar R = p) :
    Eqs S g ↔ ∃ t : Fin r → Rˣ, g.val = T w t := by
  haveI : CharP R p := hr ▸ ringChar.charP R
  letI : Algebra (ZMod p) R := ZMod.algebra _ _
  constructor
  · intro hg
    obtain ⟨A,hA,y,rfl⟩ := lift_unit (p:=p) g
    have h' := eq_back A.val.toRingHom (fun _ _ e => Subtype.ext e) hg
    obtain ⟨t,rfl⟩ := (fg_torus p h he y).mp h'
    rw [go_unitT]
    exact ⟨_,rfl⟩
  · rintro ⟨t,ht⟩
    have eq : g = unitT w t := Units.ext ht
    obtain ⟨A,hA,s,hs⟩ := lift_t (p:=p) t
    rw [eq,←hs,←go_unitT]
    exact ((fg_torus p h he _).mpr ⟨s,rfl⟩).go _
end Transfer
section Action
abbrev Y (r : ℕ) := X r →+ ℤ
def coord (μ : Y r) : X r := fun j => μ (Pi.single j 1)
lemma pair_add (x y z : X r) : pair (x+y) z = pair x z + pair y z := by
  simp only [pair,Pi.add_apply,add_mul,Finset.sum_add_distrib]
lemma pair_smul (d : ℤ) (x y : X r) : pair (d • x) y = d * pair x y := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
lemma pair_comm (x y : X r) : pair x y = pair y x := by simp only [pair,mul_comm]
def dual (y : X r) : Y r := ⟨⟨fun x => pair x y,by simp [pair]⟩,fun x z => pair_add x z y⟩
lemma dual_app (y x : X r) : dual y x = pair x y := rfl
lemma coord_dual (y : X r) : coord (dual y) = y := by
  ext j
  simp [coord,dual_app,pair,Pi.single_apply,ite_mul]
lemma each_basis (x : X r) : x = each (fun i => Pi.single i 1) x := by
  ext j
  simp [each_apply,Pi.single_apply,mul_ite]
lemma dual_sum (μ : Y r) (w : Fin n → X r) (e : Fin n → ℤ) :
    μ (each w e) = ∑ i,e i * μ (w i) := by
  simp only [each,map_sum,map_zsmul,smul_eq_mul]
lemma eval_dual (μ : Y r) (x : X r) : μ x = pair x (coord μ) := by
  conv_lhs => rw [each_basis x,dual_sum]
  rfl
lemma dual_coord (μ : Y r) : dual (coord μ) = μ := AddMonoidHom.ext fun x => (eval_dual μ x).symm
lemma dual_unique (e : X r) : ∃! μ : Y r,∀ x,μ x = pair x e :=
  ⟨dual e,fun _ => rfl,fun _ h => AddMonoidHom.ext h⟩
lemma Span.sep (hw : Span w) {x y : X r} (h : ∀ i,pair x (w i) = pair y (w i)) : x = y := by
  have he : dual x = dual y := by
    apply AddMonoidHom.ext
    intro m
    obtain ⟨e,rfl⟩ := hw.sum m
    rw [dual_sum,dual_sum]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (e i * ·) (by rw [dual_app,dual_app,pair_comm _ x,pair_comm _ y,h])
  rw [←coord_dual x,he,coord_dual]

variable {Γ : Type} [Group Γ] {u : Fin n → X r} {σ τ : Γ →* Equiv.Perm (Fin n)}
def Pres (σ τ : Γ →* Equiv.Perm (Fin n)) (w u : Fin n → X r) :=
  ∀ g i j,pair (w (σ g i)) (u (τ g j)) = pair (w i) (u j)
abbrev Autom (r : ℕ) := (X r ≃ₗ[ℤ] X r)
lemma action (hw : Span w) (hu : Span u) (hp : Pres σ τ w u) :
    ∃ a : Γ →* Autom r, (∀ g i,a g (w i) = w (σ g i)) ∧
      ∀ g x j,pair (a g x) (u (τ g j)) = pair x (u j) := by
  classical
  have hex (g : Γ) (x : X r) : ∃ y : X r,∀ j,pair y (u (τ g j)) = pair x (u j) := by
    obtain ⟨e,rfl⟩ := hw.sum x
    refine ⟨each (fun i => w (σ g i)) e,fun j => ?_⟩
    change dual _ _ = dual _ _
    rw [dual_sum,dual_sum]
    simp only [dual_app,hp g]
  choose b hb using hex
  have hp' (g : Γ) (x : X r) (j) :
      pair (b g x) (u j) = pair x (u (τ g⁻¹ j)) := by
    simpa only [←Equiv.Perm.mul_apply,←map_mul,mul_inv_cancel,map_one,Equiv.Perm.one_apply] using hb g x (τ g⁻¹ j)
  have mul (g d : Γ) (x : X r) : b (g*d) x = b g (b d x) := by
    apply hu.sep
    intro j
    rw [hp',hp',hp',mul_inv_rev,map_mul,Equiv.Perm.mul_apply]
  have one (x : X r) : b 1 x = x := by
    apply hu.sep
    intro j
    rw [hp',inv_one,map_one];rfl
  let f (g : Γ) : Autom r :=
    { toFun := b g
      invFun := b g⁻¹
      left_inv := fun x => by rw [←mul,inv_mul_cancel,one]
      right_inv := fun x => by rw [←mul,mul_inv_cancel,one]
      map_add' := fun x y => hu.sep fun j => by rw [hp',pair_add,pair_add,hp',hp']
      map_smul' := fun d x => hu.sep fun j => by
        change pair _ _ = pair (d • b g x) _
        rw [hp',pair_smul,pair_smul,hp'] }
  let a : Γ →* Autom r :=
    ⟨⟨f,LinearEquiv.ext one⟩,fun g d => LinearEquiv.ext (mul g d)⟩
  refine ⟨a,?_,hb⟩
  intro g i
  apply hu.sep
  intro j
  obtain ⟨j,rfl⟩ := (τ g).surjective j
  exact (hb g (w i) j).trans (hp g i j).symm
lemma kernel {a : Γ →* Autom r} (hw : Span w)
    (hs : ∀ g i,a g (w i) = w (σ g i)) (hh : ∀ g, (∀ i,w (σ g i)=w i) → σ g = 1)
    (g : Γ) : a g = 1 ↔ σ g = 1 := by
  constructor
  · intro h
    exact hh _ (fun i => by rw [←hs,h];rfl)
  · intro h
    apply LinearEquiv.ext
    intro x
    obtain ⟨e,rfl⟩ := hw.sum x
    change a g (each w e) = each w e
    simp only [each,map_sum,map_smul,hs,h,Equiv.Perm.one_apply]
abbrev Bc (F : Type) [Field F] := AlgebraicClosure F
abbrev GalC (F : Type) [Field F] := Bc F ≃ₐ[F] Bc F
lemma finite_ker (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [CharP F p]
    (σ : GalC F →* Equiv.Perm (Fin n)) (ho : IsOpen (σ.ker : Set (GalC F))) :
    ∃ L : IntermediateField F (Bc F),FiniteDimensional F L ∧ IsGalois F L ∧
      ∀ g : GalC F,(∀ y : L,g y.val = y.val) → σ g = 1 := by
  obtain ⟨M,hM,hm⟩ := (krullTopology_mem_nhds_one_iff F (Bc F) (σ.ker : Set (GalC F))).mp
    (ho.mem_nhds σ.ker.one_mem)
  let K := separableClosure F (Bc F)
  let N := M ⊓ K
  let c : N →ₐ[F] M := IntermediateField.inclusion inf_le_left
  have : FiniteDimensional F N := FiniteDimensional.of_injective c.toLinearMap c.injective
  have : Algebra.IsSeparable F N := (le_separableClosure_iff _ _ _).mp inf_le_right
  let L := IntermediateField.normalClosure F (↥N) (Bc F)
  have hl : N ≤ L := IntermediateField.le_normalClosure N
  have hg : IsGalois F L := ⟨⟩
  refine ⟨L,inferInstance,hg,fun g h => hm ?_⟩
  apply (IntermediateField.mem_fixingSubgroup_iff M g).mpr
  intro x hx
  obtain ⟨m,z,hz⟩ := IsPurelyInseparable.pow_mem K p x
  apply iterateFrobenius_inj (Bc F) p m
  rw [iterateFrobenius_def,iterateFrobenius_def,←map_pow]
  exact h ⟨_,hl ⟨pow_mem hx _,hz ▸ z.property⟩⟩
end Action
section Cob
def pull (a : Autom r) (μ : Y r) := μ.comp a.toLinearMap.toAddMonoidHom
def delta (a : Autom r) : Y r →ₗ[ℤ] Y r :=
  AddMonoidHom.toIntLinearMap
    ⟨⟨fun μ => μ - pull a μ,by ext x;simp [pull]⟩,by
      intro μ ν
      ext x
      simp only [AddMonoidHom.sub_apply,pull,AddMonoidHom.comp_apply,AddMonoidHom.add_apply]
      abel⟩
def evalC (t : Fin r → kˣ) (μ : Y r) := ev t (coord μ)
lemma evalC_add (t : Fin r → kˣ) (μ ν : Y r) :
    evalC t (μ+ν) = evalC t μ * evalC t ν := ev_add _ _ _
lemma evalC_sub (t : Fin r → kˣ) (μ ν : Y r) :
    evalC t (μ-ν) = evalC t μ / evalC t ν := ev_sub _ _ _
lemma evalC_dual (t : Fin r → kˣ) (x : X r) : evalC t (dual x) = ev t x := by
  rw [evalC,coord_dual]

lemma allC (f : Y r →ₗ[ℤ] Additive kˣ) :
    ∃ t : Fin r → kˣ,∀ μ,Additive.toMul (f μ) = evalC t μ := by
  let b (i : Fin r) := dual (Pi.single i (1:ℤ) : X r)
  refine ⟨fun i => Additive.toMul (f (b i)),?_⟩
  intro μ
  have eq : μ = ∑ i,coord μ i • b i := by
    apply AddMonoidHom.ext
    intro x
    rw [eval_dual μ x,AddMonoidHom.finsetSum_apply]
    unfold pair
    apply Finset.sum_congr rfl
    intro i _
    simp [b,AddMonoidHom.smul_apply,smul_eq_mul,dual_app,pair,Pi.single_apply,mul_ite,mul_comm]
  conv_lhs => rw [eq]
  simp only [map_sum,map_smul,toMul_sum,toMul_zsmul,evalC,ev]

def divNat (k : Type) [Field k] [IsAlgClosed k] : DivisibleBy (Additive kˣ) ℕ := by
  apply divisibleByOfSMulRightSurj
  intro n hn x
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (Additive.toMul x).val (Nat.pos_of_ne_zero hn)
  have h0 : u ≠ 0 := by
    intro e
    rw [e,zero_pow hn] at hu
    exact (Additive.toMul x).ne_zero hu.symm
  refine ⟨Additive.ofMul (Units.mk0 u h0),Additive.toMul.injective ?_⟩
  rw [toMul_nsmul]
  exact Units.ext (by rw [Units.val_pow_eq_pow_val];exact hu)

lemma extendC [IsAlgClosed k] (d : Y r →ₗ[ℤ] Y r) (q : Y r →ₗ[ℤ] Additive kˣ)
    (h : LinearMap.ker d ≤ LinearMap.ker q) :
    ∃ f : Y r →ₗ[ℤ] Additive kˣ,∀ μ,f (d μ) = q μ := by
  letI := divNat k
  letI : DivisibleBy (Additive kˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  haveI : Module.Injective ℤ (Additive kˣ) := (Module.Baer.of_divisible _).injective
  let g := (LinearMap.ker d).liftQ q h
  let i := d.range.subtype.comp d.quotKerEquivRange.toLinearMap
  have hi : Function.Injective i := Subtype.val_injective.comp d.quotKerEquivRange.injective
  obtain ⟨f,hf⟩ := Module.Injective.out i hi g
  exact ⟨f,fun μ => hf (Submodule.Quotient.mk μ)⟩

lemma cob [IsAlgClosed k] (a : Autom r) (z t : Fin r → kˣ) :
    (∀ μ : Y r,(∀ x,μ (a x) = μ x) → evalC z μ = evalC t μ) ↔
    ∃ s : Fin r → kˣ,∀ μ,evalC z μ = evalC s μ * evalC t μ / evalC s (pull a μ) := by
  constructor
  · intro h
    let q : Y r →ₗ[ℤ] Additive kˣ := AddMonoidHom.toIntLinearMap
      ⟨⟨fun μ => Additive.ofMul (evalC z μ / evalC t μ),by simp [evalC,ev,coord]⟩,by
        intro μ ν
        apply Additive.toMul.injective
        change evalC z (μ+ν) / evalC t (μ+ν) = evalC z μ / evalC t μ * (evalC z ν / evalC t ν)
        rw [evalC_add,evalC_add,div_mul_div_comm]⟩
    have hk : LinearMap.ker (delta a) ≤ LinearMap.ker q := by
      intro μ hμ
      have he : μ = pull a μ := sub_eq_zero.mp (show μ - pull a μ = 0 from hμ)
      change Additive.ofMul (evalC z μ / evalC t μ) = 0
      rw [h μ (fun x => DFunLike.congr_fun he.symm x),div_self']
      rfl
    obtain ⟨f,hf⟩ := extendC _ _ hk
    obtain ⟨s,hs⟩ := allC f
    refine ⟨s,fun μ => ?_⟩
    have he : evalC s (μ - pull a μ) = evalC z μ / evalC t μ :=
      (hs (delta a μ)).symm.trans (congrArg Additive.toMul (hf μ))
    rw [evalC_sub,div_eq_div_iff_mul_eq_mul] at he
    rw [he,mul_div_cancel_right]
  · rintro ⟨s,hs⟩ μ h
    have eq : pull a μ = μ := AddMonoidHom.ext h
    rw [hs,eq,mul_div_cancel_left]
lemma Span.characters {u : Fin n → X r} (hu : Span u) (f g : Y r → kˣ)
    (hf : ∀ μ ν,f (μ+ν) = f μ * f ν) (hg : ∀ μ ν,g (μ+ν) = g μ * g ν)
    (he : ∀ i,f (dual (u i)) = g (dual (u i))) (μ : Y r) : f μ = g μ := by
  have aux (h : Y r → kˣ) (hh : ∀ μ ν,h (μ+ν) = h μ * h ν) (e : Fin n → ℤ) :
      h (dual (each u e)) = ∏ i,h (dual (u i)) ^ e i := by
    have hz : h 0 = 1 := mul_left_cancel ((hh 0 0).symm.trans (by simp))
    let a : Y r →+ Additive kˣ :=
      ⟨⟨fun μ => Additive.ofMul (h μ),congrArg Additive.ofMul hz⟩,fun μ ν => congrArg Additive.ofMul (hh μ ν)⟩
    have hl : dual (each u e) = ∑ i,e i • dual (u i) := by
      apply AddMonoidHom.ext
      intro x
      rw [AddMonoidHom.finsetSum_apply,dual_app,pair_comm]
      change dual x (each u e) = _
      rw [dual_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [AddMonoidHom.smul_apply,smul_eq_mul,dual_app,dual_app,pair_comm]
    change Additive.toMul (a (dual _)) = _
    rw [hl,map_sum,toMul_sum]
    simp only [map_zsmul,toMul_zsmul]
    rfl
  obtain ⟨e,he'⟩ := hu.sum (coord μ)
  rw [←dual_coord μ,he',aux f hf,aux g hg]
  simp_rw [he]

variable {u : Fin n → X r} {a : Autom r} {b : Equiv.Perm (Fin n)}
def Compat (a : Autom r) (b : Equiv.Perm (Fin n)) (u : Fin n → X r) :=
  ∀ x i,pair (a x) (u i) = pair x (u (b i))
lemma Compat.pull (h : Compat a b u) (i : Fin n) :
    TcV.pull a (dual (u i)) = dual (u (b i)) := AddMonoidHom.ext (fun x => h x i)
lemma pull_add (a : Autom r) (μ ν : Y r) : pull a (μ+ν) = pull a μ + pull a ν := rfl
def rot (b : Equiv.Perm (Fin n)) (g : Mat n k) : Mat n k :=
  Matrix.of fun i j => g (b i) (b j)
lemma rot_diag (b : Equiv.Perm (Fin n)) (f : Fin n → k) :
    rot b (Matrix.diagonal f) = Matrix.diagonal (fun i => f (b i)) := by
  ext i j
  simp [rot,Matrix.diagonal_apply]
lemma valT (u : Fin n → X r) (t : Fin r → kˣ) (i) : T u t i i = (ev t (u i)).val :=
  Matrix.diagonal_apply_eq _ _
lemma invT {d : (Mat n k)ˣ} {t : Fin r → kˣ} (h : d.val = T u t) :
    d.inv = Matrix.diagonal fun i => ((ev t (u i))⁻¹).val := by
  have hd : d = unitT u t := Units.ext h
  rw [hd];rfl
lemma diag_eq {f g : Fin n → k} :
    Matrix.diagonal f = Matrix.diagonal g ↔ ∀ i,f i = g i := by
  constructor
  · intro h i
    simpa only [Matrix.diagonal_apply_eq] using congrArg (fun x : Mat n k => x i i) h
  · exact fun h => congrArg Matrix.diagonal (funext h)
lemma coc (h : Compat a b u) (hu : Span u) (z s t : Fin r → kˣ)
    (he : T u z = T u s * rot b (T u t)) (μ : Y r) :
    evalC z μ = evalC s μ * evalC t (pull a μ) := by
  unfold T at he
  rw [rot_diag,Matrix.diagonal_mul_diagonal,diag_eq] at he
  apply hu.characters (evalC z) (fun ν => evalC s ν * evalC t (pull a ν)) (evalC_add z) _ _ μ
  · intro ν η
    simp only [pull_add,evalC_add];ac_rfl
  · intro i
    rw [h.pull,evalC_dual,evalC_dual,evalC_dual]
    exact Units.ext (he i)

lemma inv_iff (h : Compat a b u) (hu : Span u) (z s t : Fin r → kˣ)
    {d : (Mat n k)ˣ} (hd : d.val = T u s) :
    T u z = d.val * T u t * rot b d.inv ↔
      ∀ μ : Y r,evalC z μ = evalC s μ * evalC t μ / evalC s (pull a μ) := by
  rw [invT hd,hd,T,T,T,rot_diag,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal,diag_eq]
  constructor
  · intro hh μ
    apply hu.characters (evalC z)
      (fun ν => evalC s ν * evalC t ν / evalC s (pull a ν)) (evalC_add z) _ _ μ
    · intro ν η
      simp only [pull_add,evalC_add,div_eq_mul_inv,mul_inv];ac_rfl
    · intro i
      rw [h.pull,evalC_dual,evalC_dual,evalC_dual,evalC_dual,div_eq_mul_inv]
      exact Units.ext (hh i)
  · intro hh i
    specialize hh (dual (u i))
    rw [h.pull,evalC_dual,evalC_dual,evalC_dual,evalC_dual,div_eq_mul_inv] at hh
    exact congrArg Units.val hh
variable {L : Subgroup (Mat n k)ˣ}
lemma unipotent [IsAlgClosed k] (h : Model L u) (hn : 0 < n) {d : L}
    (hd : (d.val.val - 1)^n = 0) : d = 1 := by
  obtain ⟨s,hs⟩ := (classification h d.val).mp d.property
  rw [hs,T,←Matrix.diagonal_one,Matrix.diagonal_sub,Matrix.diagonal_pow] at hd
  apply Subtype.ext
  apply Units.ext
  change d.val.val = 1
  rw [hs,T,←Matrix.diagonal_one,diag_eq]
  intro i
  have hi := congrArg (fun x : Mat n k => x i i) hd
  simp only [Matrix.diagonal_apply_eq,Pi.pow_apply,Matrix.zero_apply,pow_eq_zero_iff hn.ne',
    sub_eq_zero] at hi
  exact hi
lemma last [IsAlgClosed k] (h : Model L u) (hn : 0 < n) (hc : Compat a b u)
    (z t : Fin r → kˣ) {ρ : L} (hρ : ρ.val.val = T u z) :
    (∃ d c : L, let s := d.val.val * T u t * rot b d.val.inv
     (c.val.val-1)^n=0 ∧ c.val.val*s=s*rot b c.val.val ∧ ρ.val.val=c.val.val*s) ↔
    ∀ μ : Y r,(∀ x,μ (a x)=μ x) → evalC z μ=evalC t μ := by
  rw [cob]
  constructor
  · rintro ⟨d,c,hh,_,h'⟩
    have he : c.val.val = 1 := congrArg (fun y : L => y.val.val) (unipotent h hn hh)
    rw [he,one_mul,hρ] at h'
    obtain ⟨s,hs⟩ := (classification h d.val).mp d.property
    exact ⟨s,(inv_iff hc h.2.2.2.1 z s t hs).mp h'⟩
  · rintro ⟨s,hs⟩
    obtain ⟨d,hd,hd'⟩ := h.2.2.2.2.1 s
    have hr : rot b (1:Mat n k) = 1 := by
      ext i j; simp [rot,Matrix.one_apply]
    have hh := (inv_iff hc h.2.2.2.1 z s t hd').mpr hs
    refine ⟨⟨d,hd⟩,1,?_⟩
    simp only [Subgroup.coe_one,Units.val_one,sub_self,zero_pow hn.ne',one_mul,hr,mul_one,hρ,hh,
      and_self]

lemma all_one (hu : Span u) {d : L} {s : Fin r → kˣ} (hs : d.val.val = T u s) :
    (∀ μ,evalC s μ = 1) ↔ d = 1 := by
  constructor
  · intro h
    apply Subtype.ext
    apply Units.ext
    change d.val.val = 1
    rw [hs,T,←Matrix.diagonal_one,diag_eq]
    intro i
    have he := h (dual (u i))
    rw [evalC_dual] at he
    exact congrArg Units.val he
  · intro h
    have he (i : Fin n) : ev s (u i) = 1 := by
      apply Units.ext
      rw [←valT u s i,←hs,h]
      exact Matrix.one_apply_eq _
    intro μ
    obtain ⟨e,h⟩ := hu.sum (coord μ)
    simp only [evalC,h,ev_each,he,one_zpow,Finset.prod_const_one]
lemma val_repr (hu : Span u) (μ : Y r) : ∃ e : Fin n → ℤ,∀ z : Fin r → kˣ,
    (evalC z μ).val = ∏ i,(T u z i i) ^ e i := by
  obtain ⟨e,he⟩ := hu.sum (coord μ)
  refine ⟨e,fun z => ?_⟩
  rw [evalC,he,ev_each]
  change (Units.coeHom k) _ = _
  rw [map_prod]
  simp only [Units.coeHom_apply,Units.val_zpow_eq_zpow_val,valT]
lemma in_alg {P : Type} [Field P] [Algebra P k] [Algebra.IsAlgebraic P k]
    (A : Subalgebra P k) (hu : Span u) {z : Fin r → kˣ}
    (h : ∀ i,T u z i i ∈ A) (μ : Y r) : (evalC z μ).val ∈ A := by
  obtain ⟨e,he⟩ := val_repr (k:=k) hu μ
  rw [he]
  let F := A.toIntermediateField fun x hx => A.inv_mem_of_algebraic
    (x:=⟨x,hx⟩) (Algebra.IsAlgebraic.isAlgebraic _)
  exact F.toSubfield.prod_mem fun i _ => F.toSubfield.zpow_mem (h i) _
lemma cont_char [TopologicalSpace k] [ContinuousMul k] [ContinuousInv₀ k]
    {Γ : Type} [TopologicalSpace Γ] {s : Set Γ} (hu : Span u) (z : Γ → Fin r → kˣ)
    (h : ∀ i,ContinuousOn (fun g => T u (z g) i i) s) (μ : Y r) :
    ContinuousOn (fun g => (evalC (z g) μ).val) s := by
  obtain ⟨e,he⟩ := val_repr (k:=k) hu μ
  simp_rw [he]
  exact continuousOn_finsetProd _ fun i _ => (h i).zpow₀ _ (fun g _ =>
    Or.inl (by rw [valT];exact (ev (z g) (u i)).ne_zero))
end Cob

end
end TcV
open TcV

set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4TorusDualLatticeCocycle : (by
  classical
  exact
    ∀ (p l n r:ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k],
    let I:=Fin n
    let J:=Fin r
    let X:=J→ ℤ
    let M:=fun R:Type=>Matrix I I R
    let pair:=fun a b:X=>∑ i,a i * b i
    let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
    let T:=fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i=>(ev t (w i)).val
    let Z:=Bool × I × I
    let coord:=fun {R:Type} (a b:M R) (i:Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin:=fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R)=>t≠0 ∧
      (∀ i j,t i j≠0→ m i - m j=a) ∧
      ∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
          (fun i=>Polynomial.C (coord (1:M R) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
        (w:I→ X) (D:Finset (X × X)) =>
      let van:=fun f:MvPolynomial Z R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root:=fun a:X=>a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f∨van h) ∧
      (∀ g:(M R)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G) ∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥) ∧
      (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i))
    let B:=AlgebraicClosure F
    let Γ:=B ≃ₐ[F] B
    let Y:=X →+ ℤ
    let con:=fun x:B=>∃ d:ℕ,0 < d∧x ^ (p ^ d)=x
    let geom:={g:Γ | ∀ x,con x→ g x=x}
    let W:={g:Γ | ∃ d:ℕ,(∀ x,con x→ g x=x ^ (p ^ d)) ∨
      (∀ x,con x→ (g⁻¹) x=x ^ (p ^ d))}
    ∀ (S:Set (MvPolynomial Z ℤ)) (w u:I→ X)
      (G:Subgroup (M B)ˣ) (L:Subgroup (M k)ˣ) (ρ:Γ→ L)
      (σ τ:Γ →* Equiv.Perm I) (A:Subalgebra (Padic l) k),
    let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
    let C:=fun g=>σ g=1
    let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ) =>
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (coord g.val g.inv) f=0
    0 < n→ (∀ g,g∈G↔eqs g) →
    model B G w ∅ → model k L u ∅ →
    IsOpen (σ.ker:Set Γ)→
    (∀ g:Γ,(C g↔τ g=1) ∧
      (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j) ∧
      (∀ x∈L,∃ y∈L,y.val=act g x.val) ∧
      (∀ i j,pair (w (σ g i)) (u (τ g j))=pair (w i) (u j)) ∧
      ((∀ i,w (σ g i)=w i)→ C g)) →
    (∀ g∈W,∀ h∈W,(ρ (g*h)).val.val=(ρ g).val.val * act g (ρ h).val.val) →
    (∀ i j,ContinuousOn (fun g=>(ρ g).val.val i j) geom) →
    FiniteDimensional (Padic l) A →
    (∀ g∈W,∀ i j,(ρ g).val.val i j∈A) →
    (∀ {R:Type} [Field R] (g:(M R)ˣ),ringChar R=p →
      (eqs g ↔ ∃ t:(J→ Rˣ),g.val=T w t)) ∧
    (∀ g:(M k)ˣ,g∈L ↔ ∃ t:(J→ kˣ),g.val=T u t) ∧
    ∃ (L₀:IntermediateField F B) (a:Γ →* (X ≃ₗ[ℤ] X))
      (c:Γ → Y → kˣ) (z:Γ → J → kˣ),
      FiniteDimensional F L₀ ∧ IsGalois F L₀ ∧
      (∀ g i,a g (w i)=w (σ g i)) ∧
      (∀ g:Γ,(∀ y:L₀,g y.val=y.val) → a g=1) ∧
      (∀ g:Γ,a g=1 ↔ C g) ∧
      (∀ g:Γ,(ρ g).val.val=T u (z g)) ∧
      (∀ g:Γ,∀ μ:Y,c g μ=∏ i,z g i ^ μ (Pi.single i 1)) ∧
      (∀ g:Γ,(∀ μ:Y,c g μ=1) ↔ ρ g=1) ∧
      (∀ g:Γ,(a g=1 ∧ ∀ μ:Y,c g μ=1) ↔ (C g ∧ ρ g=1)) ∧
      (∀ μ:Y,∀ x:X,μ x=pair x (fun i => μ (Pi.single i 1))) ∧
      (∀ e:X,∃! μ:Y,∀ x:X,μ x=pair x e) ∧
      (∀ g∈W,∀ μ:Y,(c g μ).val∈A) ∧
      (∀ μ:Y,ContinuousOn (fun g=>(c g μ).val) geom) ∧
      (∀ g∈W,∀ μ ν:Y,c g (μ+ν)=c g μ*c g ν) ∧
      (∀ g∈W,∀ h∈W,∀ μ:Y,
        c (g*h) μ=c g μ*c h (μ.comp (a g).toLinearMap.toAddMonoidHom)) ∧
      ∀ (g:Γ) (t:J→ kˣ),
        ((∃ d b:L,let s:=d.val.val * T u t * act g d.val.inv
          (b.val.val-1)^n=0 ∧ b.val.val*s=s*act g b.val.val ∧
            (ρ g).val.val=b.val.val*s) ↔
        (∀ μ:Y,(∀ x:X,μ (a g x)=μ x) →
          c g μ=∏ i,t i ^ μ (Pi.single i 1)))) := by
  classical
  intro p l n r hp hl F k _ _ _ _ _ _ _
  intro I J X M pair ev T Z coord pin model B Γ Y con geom W
  intro S w u G L ρ σ τ A act C eqs hn hG hM hL ho hs hc hct hfin hA
  letI : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  have hw : Model G w := hM
  have hu : Model L u := hL
  have hsp : Span u := hu.2.2.2.1
  have he : ∀ g,g∈G ↔ Eqs S g := hG
  refine ⟨fun {_} [_] g h => transfer hw he g h, classification hu,?_⟩
  obtain ⟨L₀,hf,hgal,hfix⟩ := finite_ker p σ ho
  have hp' : Pres σ τ w u := fun g => (hs g).2.2.2.1
  obtain ⟨a,ha,hpair⟩ := action hw.2.2.2.1 hsp hp'
  have hk (g : Γ) : a g = 1 ↔ C g := kernel hw.2.2.2.1 ha (fun s => (hs s).2.2.2.2) g
  have hb (g : Γ) : Compat (a g) (τ g⁻¹) u := by
    intro x i
    simpa only [←Equiv.Perm.mul_apply,←map_mul,mul_inv_cancel,map_one,Equiv.Perm.one_apply]
      using hpair g x (τ g⁻¹ i)
  have hz' (g : Γ) : ∃ t, (ρ g).val.val = T u t :=
    (classification hu _).mp (ρ g).property
  choose z hz using hz'
  have h1 (g : Γ) : (∀ μ,evalC (z g) μ=1) ↔ ρ g=1 := all_one hsp (hz g)
  refine ⟨L₀,a,fun g => evalC (z g),z,hf,hgal,ha,fun g h => (hk g).mpr (hfix g h),hk,
    hz,fun _ _ => rfl,h1,fun g => and_congr (hk g) (h1 g),eval_dual,dual_unique,?_,?_,
    fun g _ => evalC_add (z g),?_,fun g t => last hu hn (hb g) (z g) t (hz g)⟩
  · intro g hg μ
    apply in_alg A hsp
    intro i
    change T u (z g) i i ∈ A
    rw [←hz]
    exact hA g hg i i
  · apply cont_char hsp
    intro i
    change ContinuousOn (fun g => T u (z g) i i) geom
    simp_rw [←hz]
    exact hct i i
  · intro g hg d hd μ
    apply coc (hb g) hsp (z (g*d)) (z g) (z d) _ μ
    change T u _ = T u _ * act g (T u _)
    rw [←hz,←hz,←hz]
    exact hc g hg d hd
