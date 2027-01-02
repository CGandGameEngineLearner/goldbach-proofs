-- Adapted from the community proof Conjectures.LanglandsBridges.V4SplitBorelSeparableConjugacy in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 733b2f1dabf780ec4faffe1a9230a0608cba8425.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Mathlib
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4RationalBorelInnerUntwisting
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4SeparableTorusRootExtraction

noncomputable section
namespace BorelModel
open MvPolynomial
open scoped Classical
abbrev Z (n:ℕ) := Bool × Fin n × Fin n
abbrev Mat (K:Type) (n:ℕ) := Matrix (Fin n) (Fin n) K
abbrev MU (K:Type) [Field K] (n:ℕ) := (Mat K n)ˣ
abbrev Pol (K:Type) [Field K] (n:ℕ) := MvPolynomial (Z n) K
variable {F K : Type} [Field F] [Field K] {m n : ℕ}
def pt (x:MU K m) (i:Z m) := if i.1 then x.val i.2.1 i.2.2 else x.inv i.2.1 i.2.2
def Van (H:Subgroup (MU K m)) (f:Pol K m) := ∀ x∈H,eval (pt x) f = 0
def Cl (H:Subgroup (MU K m)) := ∀ x:MU K m,(∀ f,Van H f → eval (pt x) f = 0) → x∈H
def Conn (H:Subgroup (MU K m)) := ∀ f g,Van H (f*g) → Van H f ∨ Van H g
def Cand (H P:Subgroup (MU K m)) := P ≤ H ∧ Group.IsSolvable P ∧ Cl P ∧ Conn P
def MaxS (H P:Subgroup (MU K m)) := Cand H P ∧ ∀ A,Cand H A → P ≤ A → A=P
def Allowed (L:Subfield K) (f:Pol K m) := ∀ i,f.coeff i ∈ L
def DefOver (L:Subfield K) (P:Subgroup (MU K m)) :=
 ∀ f, Van P f → f ∈ Ideal.span {q | Van P q ∧ Allowed L q}
variable {H P:Subgroup (MU K m)} {G Q:Subgroup (MU K n)}

variable {L M:Subfield K}
def mov (s:K →+* K) : MU K m →* MU K m := Matrix.GeneralLinearGroup.map s

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma pt_mov (s:K →+* K) (x:MU K m) (i:Z m) :
    pt (mov s x) i = s (pt x i) := by
  unfold pt
  split <;> rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma poly_mov (s:K →+* K) (x:MU K m) (f:Pol K m) :
    eval (pt (mov s x)) (MvPolynomial.map s f) = s (eval (pt x) f) := by
  have e : (eval (pt (mov s x))).comp (MvPolynomial.map s) = s.comp (eval (pt x)) := by
    ext a <;> simp [pt_mov]
  exact DFunLike.congr_fun e f

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma vanish_mov (s:K ≃+* K) (h:∀ x ∈ H, mov s.symm.toRingHom x ∈ H)
    {f:Pol K m} (hf:Van H f) : Van H (MvPolynomial.map s.toRingHom f) := by
  intro x hx
  have eq : mov s.toRingHom (mov s.symm.toRingHom x) = x := by
    apply Units.ext
    ext i j
    exact s.apply_symm_apply _
  rw [←eq,poly_mov,hf _ (h x hx),map_zero]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma project {f:Pol K m} (hf:Allowed L f) :
    ∃ a:MvPolynomial (Z m) L, MvPolynomial.map L.subtype a = f := by
  apply mem_range_map_iff_coeffs_subset.mpr
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_coeffs_iff.mp hz
  exact ⟨⟨_,hf i⟩,rfl⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma allowed_map (f:MvPolynomial (Z m) L) : Allowed L (MvPolynomial.map L.subtype f) := by
  intro i
  rw [coeff_map]
  exact (f.coeff i).property

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma descend {J:Type} (L M:Subfield K) (s:J→K ≃+* K)
    (hs:∀ j x, x∈L → s j x∈L)
    (hm:∀ j,∀ x∈H, mov (s j).symm.toRingHom x∈H)
    (hd:∀ x∈L,(∀ j,s j x=x) → x∈M)
    (f:Pol K m) (hf:Van H f) (ha:Allowed L f) :
    f ∈ Ideal.span {q | Van H q ∧ Allowed M q} := by
  let T := Ideal.span {q | Van H q ∧ Allowed M q}
  change f ∈ T
  generalize he : f.support = S
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    subst S
    by_cases hz : f=0
    · rw [hz]; exact zero_mem T
    obtain ⟨i,hi⟩ := Finset.nonempty_of_ne_empty (mt support_eq_empty.mp hz)
    have hi' := mem_support_iff.mp hi
    by_cases he : ∃ g:Pol K m, Van H g ∧ Allowed L g ∧ g ≠ 0 ∧ g.support ⊂ f.support
    · obtain ⟨g,hg,hl,hn,hgsub⟩ := he
      obtain ⟨j,hj⟩ := Finset.nonempty_of_ne_empty (mt support_eq_empty.mp hn)
      have hj' := mem_support_iff.mp hj
      have hf' : j ∈ f.support := hgsub.1 hj
      let c := f.coeff j / g.coeff j
      have hc : c∈L := div_mem (ha j) (hl j)
      let u := f - C c * g
      have hu : Van H u := by
        intro x hx
        simp [u,hf x hx,hg x hx]
      have hu' : Allowed L u := by
        intro a
        rw [show u = f - C c * g from rfl,coeff_sub,coeff_C_mul]
        exact sub_mem (ha a) (mul_mem hc (hl a))
      have huu : u.support ⊂ f.support := by
        have hs' : u.support ⊆ f.support := by
          intro a h
          by_contra h'
          have h'' : a ∉ g.support := fun t => h' (hgsub.1 t)
          rw [mem_support_iff,not_not] at h' h''
          apply (mem_support_iff.mp h)
          simp [u,coeff_C_mul,h',h'']
        apply (Finset.ssubset_iff_of_subset hs').mpr
        refine ⟨j,hf',?_⟩
        simp [mem_support_iff,u,coeff_C_mul,c,div_mul_cancel₀ _ hj']
      have h1 := ih _ hgsub g hg hl rfl
      have h2 := ih _ huu u hu hu' rfl
      have h3 := T.add_mem h2 (T.mul_mem_left (C c) h1)
      rwa [show u + C c * g = f from sub_add_cancel _ _] at h3
    let g := C (f.coeff i)⁻¹ * f
    have hv : Van H g := by
      intro x hx
      simp [g,hf x hx]
    have hl : Allowed L g := by
      intro a
      rw [show g = C (f.coeff i)⁻¹ * f from rfl,coeff_C_mul]
      exact mul_mem (inv_mem (ha i)) (ha a)
    have hh (j:J) : MvPolynomial.map (s j).toRingHom g = g := by
      by_contra hn
      apply he
      refine ⟨MvPolynomial.map (s j).toRingHom g - g,?_,?_,sub_ne_zero.mpr hn,?_⟩
      · intro x hx
        rw [map_sub,vanish_mov _ (hm j) hv x hx,hv x hx,sub_self]
      · intro a
        rw [coeff_sub,coeff_map]
        exact sub_mem (hs _ _ (hl a)) (hl a)
      have hsub : (MvPolynomial.map (s j).toRingHom g - g).support ⊆ f.support := by
        intro a h
        by_contra h'
        rw [mem_support_iff,not_not] at h'
        apply mem_support_iff.mp h
        simp [coeff_map,g,coeff_C_mul,h']
      apply (Finset.ssubset_iff_of_subset hsub).mpr
      refine ⟨i,hi,?_⟩
      have ei : g.coeff i = 1 := by rw [show g = C (f.coeff i)⁻¹ * f from rfl,coeff_C_mul,inv_mul_cancel₀ hi']
      simp [mem_support_iff,coeff_map,ei]
    have hg : g∈T := by
      refine Ideal.subset_span ⟨hv,fun a => hd _ (hl a) ?_⟩
      intro j
      exact (coeff_map (s j).toRingHom g a).symm.trans (congrArg (fun u:Pol K m => u.coeff a) (hh j))
    have hh' := T.mul_mem_left (C (f.coeff i)) hg
    rwa [show g = C (f.coeff i)⁻¹ * f from rfl,←mul_assoc,← map_mul,mul_inv_cancel₀ hi',map_one,one_mul] at hh'

abbrev B (F:Type) [Field F] := AlgebraicClosure F
def Sep (F:Type) [Field F] := (separableClosure F (B F)).toSubfield

section
variable {e:H ≃* G}
structure Match (e:H ≃* G) (P:Subgroup (MU K m)) (Q:Subgroup (MU K n)) : Prop where
  hp : P ≤ H
  hq : Q ≤ G
  iff : ∀ x:H,x.val∈P ↔ (e x).val∈Q
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma Match.symm (h:Match e P Q) : Match e.symm Q P := by
  refine ⟨h.hq,h.hp,fun x => ?_⟩
  simpa using (h.iff (e.symm x)).symm

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma match_exists (e:H ≃* G) (hp:P ≤ H) : ∃ Q,Match e P Q := by
  let Q := (P.subgroupOf H).map (G.subtype.comp e.toMonoidHom)
  refine ⟨Q,hp,?_,?_⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := Subgroup.mem_map.mp hy
    exact (e x).property
  intro x
  constructor
  · intro hx
    exact Subgroup.mem_map.mpr ⟨x,hx,rfl⟩
  intro hx
  obtain ⟨y,hy,he⟩ := Subgroup.mem_map.mp hx
  have ey : y=x := e.injective (Subtype.ext he)
  subst y
  exact hy

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma Match.sol (h:Match e P Q) (hs:Group.IsSolvable P) : Group.IsSolvable Q := by
  let f := (G.subtype.comp e.toMonoidHom).comp (Subgroup.inclusion h.hp)
  let u : P →* Q := f.codRestrict Q (fun x => (h.iff _).mp x.property)
  apply Group.isSolvable_of_surjective (f:=u)
  intro y
  let x := (⟨y.val,h.hq y.property⟩ : G)
  let z : P := ⟨(e.symm x).val,(h.symm.iff x).mp y.property⟩
  exact ⟨z,Subtype.ext (congrArg (fun t:G => t.val) (e.apply_symm_apply x))⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma Match.mono {A:Subgroup (MU K m)} {C:Subgroup (MU K n)}
    (h:Match e P Q) (h':Match e A C) (he:P≤A) : Q≤C := by
  intro y hy
  let x : G := ⟨y,h.hq hy⟩
  exact (h'.symm.iff x).mpr (he ((h.symm.iff x).mp hy))

def Poly (L:Subfield K) (e:H ≃* G) :=
  ∀ i:Z n,∃ f:Pol K m, Allowed L f ∧ ∀ x:H,eval (pt x.val) f = pt (e x).val i
def Pull (L:Subfield K) (e:H ≃* G) (φ:Pol K n →+* Pol K m) :=
  (∀ f:Pol K n, Allowed L f → Allowed L (φ f)) ∧
  (∀ x:H,∀ f:Pol K n,eval (pt x.val) (φ f) = eval (pt (e x).val) f)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma poly_pull (he:Poly L e) : ∃ φ,Pull L e φ := by
  choose u hu eu using he
  choose v hv using fun i => project (hu i)
  let φ : Pol K n →+* Pol K m := eval₂Hom C u
  let ψ : Pol L n →+* Pol L m := eval₂Hom C v
  refine ⟨φ,?_,?_⟩
  · intro f hf
    obtain ⟨a,rfl⟩ := project hf
    have eq : φ.comp (MvPolynomial.map L.subtype) = (MvPolynomial.map L.subtype).comp ψ := by
      ext i <;> simp [φ,ψ,hv]
    rw [show φ _ = MvPolynomial.map L.subtype (ψ a) from DFunLike.congr_fun eq a]
    exact allowed_map _
  intro x f
  have eq : (eval (pt x.val)).comp φ = eval (pt (e x).val) := by
    ext i <;> simp [φ,eu]
  exact DFunLike.congr_fun eq f

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma Match.cand (h:Match e P Q) (he:Poly L e) (hr:Poly L e.symm)
    (hc:Cl G) (hP:Cand H P) : Cand G Q := by
  obtain ⟨φ,_,hφ⟩ := poly_pull he
  obtain ⟨ψ,_,hψ⟩ := poly_pull hr
  have eq (f:Pol K n) : Van P (φ f) ↔ Van Q f := by
    constructor
    · intro hf x hx
      let y : G := ⟨x,h.hq hx⟩
      have heq := hf _ ((h.symm.iff y).mp hx)
      rw [hφ,e.apply_symm_apply] at heq
      exact heq
    intro hf x hx
    let y : H := ⟨x,h.hp hx⟩
    rw [show eval (pt x) (φ f) = _ from hφ y f]
    exact hf _ ((h.iff y).mp hx)
  refine ⟨h.hq,h.sol hP.2.1,?_,?_⟩
  · intro x hx
    have hxG := hc x (fun f hf => hx f (fun y hy => hf y (h.hq hy)))
    let y : G := ⟨x,hxG⟩
    apply (h.symm.iff y).mpr
    apply hP.2.2.1
    intro f hf
    rw [←hψ]
    apply hx
    intro z hz
    let v : G := ⟨z,h.hq hz⟩
    rw [show eval (pt z) (ψ f) = _ from hψ v f]
    exact hf _ ((h.symm.iff v).mp hz)
  intro f g hfg
  have hfg' := (eq _).mpr hfg
  rw [map_mul] at hfg'
  exact (hP.2.2.2 _ _ hfg').imp (eq _).mp (eq _).mp

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma Match.maxS (h:Match e P Q) (he:Poly L e) (hr:Poly L e.symm)
    (hc:Cl H) (hd:Cl G) (hP:MaxS H P) : MaxS G Q := by
  refine ⟨h.cand he hr hd hP.1,?_⟩
  intro A ha hqa
  obtain ⟨D,hD⟩ := match_exists e.symm ha.1
  have hde := hP.2 D (hD.cand hr he hc ha) (h.symm.mono hD hqa)
  subst D
  exact le_antisymm (hD.symm.mono h le_rfl) hqa
end

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma Match.defOver {e:H ≃* G} (h:Match e P Q) (he:Poly L e) (hr:Poly L e.symm)
    (hg:DefOver L G) (hp:DefOver L P) : DefOver L Q := by
  intro f hf
  obtain ⟨φ,_,hφ⟩ := poly_pull he
  obtain ⟨ψ,hl,hψ⟩ := poly_pull hr
  let I := Ideal.span {q | Van Q q ∧ Allowed L q}
  have h₁ : Van P (φ f) := by
    intro x hx
    let y : H := ⟨x,h.hp hx⟩
    exact (hφ y f).trans (hf _ ((h.iff y).mp hx))
  have h₂ : ψ (φ f) ∈ I := by
    change φ f ∈ Ideal.comap ψ I
    apply Ideal.span_le.mpr _ (hp _ h₁)
    rintro q ⟨hq,ha⟩
    change ψ q∈I
    refine Ideal.subset_span ⟨?_,hl _ ha⟩
    intro y hy
    let x:G := ⟨y,h.hq hy⟩
    exact (hψ x q).trans (hq _ ((h.symm.iff x).mp hy))
  have h₃ : Van G (f-ψ (φ f)) := by
    intro y hy
    let x:G := ⟨y,hy⟩
    have eq := (hψ x (φ f)).trans (hφ (e.symm x) f)
    rw [e.apply_symm_apply] at eq
    rw [map_sub,sub_eq_zero]
    exact eq.symm
  have h₄ : f-ψ (φ f)∈I := by
    apply Ideal.span_le.mpr _ (hg _ h₃)
    rintro q ⟨hq,ha⟩
    exact Ideal.subset_span ⟨fun y hy => hq y (h.hq hy),ha⟩
  exact (sub_add_cancel _ _ : f - ψ (φ f) + ψ (φ f) = f) ▸ I.add_mem h₄ h₂


end BorelModel
end
noncomputable section
namespace GeomBorel
open scoped Classical
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC LiuWeyl.WN
open Matrix hiding zpow_neg inv_zpow
open RPar RPar.Roots RBU
open TcV (pts gd)
open ResearchSupport.Defs.Ramanujan.PinOnlyC3
variable {k:Type} [Field k] {n r:ℕ}
variable {G H Q : Subgroup (M k n)ˣ} {w : Fin n → TcV.X r}
  {D : Finset (TcV.X r × TcV.X r)} {h : TcV.X r} {v:Fin n→ℤ}

open scoped commutatorElement

def standard (G:Subgroup (M k n)ˣ) (v:Fin n→ℤ) : Subgroup (M k n)ˣ where
  carrier := {x | x∈G ∧ High v 0 x.val}
  one_mem' := ⟨G.one_mem,highOne _⟩
  mul_mem' := by
    intro a b ha hb
    exact ⟨G.mul_mem ha.1 hb.1,by change High v 0 (a.val*b.val); simpa only [add_zero] using (ha.2.mul hb.2)⟩
  inv_mem' := by
    intro a ha
    refine ⟨G.inv_mem ha.1,?_⟩
    change High v 0 a.inv
    rw [←TcV.un_inv]
    exact ha.2.inv a.isUnit

def fil (H:Subgroup (M k n)ˣ) (v:Fin n→ℤ) (i:ℤ) (hi:0 < i) : Subgroup H where
  carrier := {x | deep v i (mat x)}
  one_mem' := deep_one
  mul_mem' := by
    intro a b ha hb
    exact (deep.prod ha hb hi).1
  inv_mem' := by
    intro a ha
    change deep v i (mat a⁻¹)
    rw [m_inv]
    exact deep.inv ha hi

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma cdeep {i:ℤ} (hi:0 < i) {x y:H} (hx:deep v i (mat x)) (hy:deep v i (mat y)) :
    deep v (i+1) (mat ⁅x,y⁆) := by
  rw [commutatorElement_def,m_mul,m_mul,m_mul,m_inv,m_inv]
  obtain ⟨h₁,e₁⟩ := hx.prod hy hi
  obtain ⟨h₂,e₂⟩ := h₁.prod (hx.inv hi) hi
  obtain ⟨h₃,e₃⟩ := h₂.prod (hy.inv hi) hi
  apply h₃.zero hi
  rw [e₃,e₂,e₁,hx.lyInv hi,hy.lyInv hi]
  abel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma piece_diag [IsAlgClosed k] (hg:Shape G w D) (hr:Roots.Reg D h)
    {x:M k n} (hx:x ∈ TcV.pts G) (hh:High (degree w h) 0 x) :
    WY.diag (piece (degree w h) 0 x) := by
  have hd := (blockT hg hr (ray_limit (gd G) hg.closed (hg.co h) hx hh) (blk_ray hh)).2
  intro i j hij
  by_cases he : degree w h i = degree w h j
  · have he' : x i j = 0 := by simpa [WC.ray,he] using hd i j hij
    simp [piece,he']
  simp [piece,sub_eq_zero,he]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma cfirst [IsAlgClosed k] (hg:Shape G w D) (hr:Roots.Reg D h)
    (x y:standard G (degree w h)) : deep (degree w h) 1 (mat ⁅x,y⁆) := by
  let u := degree w h
  have hx : High u 0 (mat x) := x.property.2
  have hy : High u 0 (mat y) := y.property.2
  have hdx := piece_diag hg hr (show mat x ∈ TcV.pts G from ⟨_,x.property.1,rfl⟩) hx
  have hdy := piece_diag hg hr (show mat y ∈ TcV.pts G from ⟨_,y.property.1,rfl⟩) hy
  have eq := (dcomm hdx hdy).eq
  rw [hx.piece_mul hy,hy.piece_mul hx,add_zero] at eq
  have d : High u 1 (mat x * mat y - mat y * mat x) := by
    intro i j hij
    rw [Matrix.sub_apply,sub_eq_zero]
    by_cases hzero : u i - u j = 0
    · have ee := congrArg (fun z:M k n => z i j) eq
      simpa [piece,hzero] using ee
    have hlt : u i - u j < 0+0 := by omega
    exact ((hx.mul hy) i j hlt).trans ((hy.mul hx) i j hlt).symm
  have hv := d.mul (show High u 0 (mat x⁻¹ * mat y⁻¹) from (x⁻¹*y⁻¹).property.2)
  rw [add_zero,sub_mul,←m_mul,←m_mul,←m_mul,←m_mul,←m_mul] at hv
  rw [show y*x*(x⁻¹*y⁻¹)=(1:standard G (degree w h)) by group,m_one,
    show x*y*(x⁻¹*y⁻¹)=⁅x,y⁆ by rw [commutatorElement_def,mul_assoc (x*y)]] at hv
  exact hv

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma stdsol [IsAlgClosed k] (hg:Shape G w D) (hr:Roots.Reg D h) :
    Group.IsSolvable (standard G (degree w h)) := by
  let A := standard G (degree w h)
  let v := degree w h
  have bound (i:ℕ) : Subgroup.derivedSeries A (i+1) ≤ fil A v (i+1) (by omega) := by
    induction i with
    | zero =>
      rw [Subgroup.derivedSeries_succ,Subgroup.commutator_le]
      exact fun x _ y _ => cfirst hg hr x y
    | succ i ih =>
      rw [Subgroup.derivedSeries_succ,Subgroup.commutator_le]
      intro x hx y hy
      exact cdeep (i:=(i:ℤ)+1) (by omega) (x:=x) (y:=y) (v:=v) (ih hx) (ih hy)
  obtain ⟨t,ht⟩ := depth_bound v
  refine (Group.isSolvable_def A).mpr ⟨t.toNat+1,le_bot_iff.mp ?_⟩
  intro x hx
  have h₁ : deep v (t.toNat+1) (mat x) := bound _ hx
  apply Subgroup.mem_bot.mpr
  apply m_inj
  rw [m_one]
  ext i j
  exact h₁.entry (by have := ht i j;omega)


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma irr_iff {A:Subgroup (M k n)ˣ} :
    ZIrreducible A ↔ (∀ f g,SatakeData.vanish A (f*g) → SatakeData.vanish A f ∨ SatakeData.vanish A g) := by
  constructor
  · intro hi f g hv
    by_contra! hk
    obtain ⟨hn,hm⟩ := hk
    unfold SatakeData.vanish at hn hm
    push Not at hn hm
    obtain ⟨x,hx,hf,hg⟩ := hi f g hn hm
    have hh := hv x hx
    rw [map_mul] at hh
    exact mul_ne_zero hf hg hh
  intro hh f g h1 h2
  by_contra! hn
  have hv : SatakeData.vanish A (f*g) := by
    intro x hx
    rw [map_mul]
    by_cases hz : MvPolynomial.eval (entriesInv x) f = 0
    · exact mul_eq_zero.mpr (Or.inl hz)
    exact mul_eq_zero.mpr (Or.inr (hn x hx hz))
  obtain ⟨x,hx,hf⟩ := h1
  obtain ⟨y,hy,hg⟩ := h2
  exact (hh f g hv).elim (fun h => hf (h x hx)) (fun h => hg (h y hy))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma std_closed (hg:ZClosed G) : ZClosed (standard G v) := by
  intro x hx
  refine ⟨hg x (fun p hp => hx p (fun y hy => hp y hy.1)),?_⟩
  intro i j hij
  have he : ∀ y ∈ standard G v, MvPolynomial.eval (entriesInv y) (MvPolynomial.X (true,i,j)) = 0 := by
    intro y hy
    rw [MvPolynomial.eval_X]
    exact hy.2 i j hij
  have hh := hx _ he
  rw [MvPolynomial.eval_X] at hh
  exact hh

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma std_irred [IsAlgClosed k] (hg:Shape G w D) (h:TcV.X r) :
    ZIrreducible (standard G (degree w h)) := by
  apply irr_iff.mpr
  apply TorBasis.from_irred
  have he : SatakeData.mats (standard G (degree w h)) = parabolic (TcV.pts G) (degree w h) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨_,hy.1,rfl⟩,hy.2⟩
    rintro ⟨⟨y,hy,rfl⟩,hx⟩
    exact ⟨_,⟨hy,hx⟩,rfl⟩
  rw [he]
  exact irr_parabolic (gd G) hg.irr hg.closed (hg.co h)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma tor_std (T:TorusChart r G) (hT:∀ t,(T.t t).val=TcV.T w t) (v:Fin n→ℤ) :
    T.t.range ≤ standard G v := by
  rintro z ⟨t,rfl⟩
  refine ⟨T.inside ⟨t,rfl⟩,?_⟩
  rw [hT]
  intro i j hij
  exact Matrix.diagonal_apply_ne _ (fun e => (sub_neg.mp hij).ne (congrArg v e))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma tor_norm (hg:Shape G w D) (T:TorusChart r G) (hT:∀ t,(T.t t).val=TcV.T w t)
    {z:(M k n)ˣ} (hz:z∈G) (hn:WY.normal (TcV.pts G) z.val) : z∈FL.normGrp T := by
  refine ⟨hz,FL.torus_norm T hz ?_⟩
  rintro y ⟨t,rfl⟩
  have ht : WY.T (TcV.pts G) (T.t t).val := by
    refine ⟨⟨_,T.inside ⟨t,rfl⟩,rfl⟩,?_⟩
    rw [hT]
    exact fun _ _ h => Matrix.diagonal_apply_ne _ h
  obtain ⟨s,hs⟩ := Roots.torus hg _ (hn.2.1 _ ht)
  refine ⟨s,Units.ext ?_⟩
  rw [hT,←hs,TcV.un_inv]
  rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma std_max [IsAlgClosed k] (hg:Shape G w D) (hr:Roots.Reg D h) :
    IsBorelOf (standard G (degree w h)) G := by
  have hM : PinBundle.Model G w D := hg
  obtain ⟨T,hT⟩ := PinLines.torus hM
  have hstd := tor_std T (w:=w) hT (degree w h)
  have hrk := rank_one_of_reductive (gd G) hg.irr hg.closed (red hg) (torparam hg) (maxt hg)
  have hb := bruhat (gd G) hg.irr hg.closed (torparam hg) (maxt hg) hrk _ (hg.co h)
  refine ⟨fun _ x => x.1,std_closed (PinLines.geom hM).1,std_irred hg h,stdsol hg hr,?_⟩
  intro A hP hA _ hi hs
  refine le_antisymm ?_ hP
  intro x hx
  obtain ⟨a,b,z,⟨s,ha,rfl⟩,⟨t,hb,rfl⟩,hp,hq,hn,he⟩ := hb _ (show x.val ∈ TcV.pts G from ⟨_,hA hx,rfl⟩)
  obtain ⟨u,hu,hu'⟩ := hn.1
  subst z
  have e : x = s*u*t := Units.ext he
  have hs' := hP (show s∈standard G (degree w h) from ⟨ha,hp⟩)
  have ht' := hP (show t∈standard G (degree w h) from ⟨hb,hq⟩)
  have huA : u∈A := by
    have hz := A.mul_mem (A.mul_mem (A.inv_mem hs') hx) (A.inv_mem ht')
    rwa [e,←mul_assoc,inv_mul_cancel_left,mul_inv_cancel_right] at hz
  have huT := FL.normalizer_of_solvable T (hstd.trans hP) hA hi hs huA (tor_norm hg T hT hu hn)
  rw [e]
  exact (standard G (degree w h)).mul_mem ((standard G (degree w h)).mul_mem ⟨ha,hp⟩
    (hstd huT)) ⟨hb,hq⟩

open PI.SS InnerForms
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma std_conjugate [IsAlgClosed k] (hg:Shape G w D) (hr:Roots.Reg D h)
    (hq:IsBorelOf Q G) :
    ∃ c:G,∀ x:G,x.val∈Q ↔ (c.val⁻¹*x.val*c.val)∈standard G (degree w h) := by
  have hM : PinBundle.Model G w D := hg
  obtain ⟨T,hT⟩ := PinLines.torus hM
  have hs := std_max hg hr
  have hG := PinLines.geom hM
  let _ : Module.Finite k (FL.FP k n) := FL.fp_finite k n
  obtain ⟨ρ,C,v,u,_⟩ := FL.full_flags hG hs T (tor_std T (w:=w) hT _)
  obtain ⟨z,hz,h0,hle⟩ := FL.borel_point ρ hq u.regular C u.closed ⟨v,u.base,u.nonzero⟩ u.stable
  obtain ⟨c,a,ha,he⟩ := u.transitive z hz h0
  have hQ := FL.borel_is_part ρ hG.1 hq u.regular h0 (u.solvable _ hz h0) hle
  refine ⟨c,fun x => ?_⟩
  constructor
  · intro hx
    rw [←u.borel]
    refine ⟨_,irr_translate (show Irr (Q : Set (MatGroup n k)) from hq.2.2.1) c.val⁻¹ c.val,
      ?_,⟨1,Q.one_mem,by simp⟩,⟨x.val,hx,rfl⟩⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (FL.stab_translates ρ ha c he ⟨y,hq.1 hy⟩).mp (hle hy)
  intro hx
  rw [←hQ]
  refine ⟨_,irr_translate (show Irr ((standard G (degree w h)) : Set (MatGroup n k))
    from hs.2.2.1) c.val c.val⁻¹,?_,⟨1,Subgroup.one_mem _,by simp⟩,⟨_,hx,by group⟩⟩
  rintro _ ⟨y,hy,rfl⟩
  have gy : c.val*y*c.val⁻¹ ∈ G :=
    G.mul_mem (G.mul_mem c.property (hs.1 hy)) (G.inv_mem c.property)
  apply (FL.stab_translates ρ ha c he ⟨_,gy⟩).mpr
  have hy' : y∈FL.LineStab ρ v := part_subset _ (by rw [←u.borel] at hy; exact hy)
  change c.val⁻¹*(c.val*y*c.val⁻¹)*c.val∈FL.LineStab ρ v
  rwa [←mul_assoc,←mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right]

open BorelModel
variable {F : Type} [Field F]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma max_iff : MaxS G Q ↔ IsBorelOf Q G := by
  constructor
  · rintro ⟨⟨hQ,hSol,hC,hI⟩,hmax⟩
    refine ⟨hQ,hC,irr_iff.mpr hI,hSol,?_⟩
    intro A hQA hAG hc hi hs
    exact hmax A ⟨hAG,hs,hc,irr_iff.mp hi⟩ hQA
  rintro ⟨hQ,hC,hI,hSol,hmax⟩
  refine ⟨⟨hQ,hSol,hC,irr_iff.mp hI⟩,?_⟩
  rintro A ⟨hAG,hs,hc,hi⟩ hQA
  exact hmax A hQA hAG hc (irr_iff.mpr hi) hs

section
variable {G Q : Subgroup (M (B F) n)ˣ}

def Uniform (G : Subgroup (M (B F) n)ˣ) : Prop :=
  ∀ s:B F→+*B F,∀ x∈G,mov s x∈G

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma int_unif (h:Roots.Integral G) : Uniform G := by
  intro s x hx
  obtain ⟨y,hy,he⟩ := h.map s _ ⟨_,hx,rfl⟩
  exact (show y = mov s x from Units.ext he) ▸ hy

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma std_unif (h:Uniform G) (v:Fin n→ℤ) : Uniform (standard G v) := by
  intro s x hx
  refine ⟨h s _ hx.1,?_⟩
  intro i j hij
  exact (congrArg s (hx.2 i j hij)).trans (map_zero _)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma sep_unif (h:Uniform G) : DefOver (Sep F) G := by
  intro f hf
  let p := ringExpChar (B F)
  have : ExpChar (separableClosure F (B F)) p :=
    (algebraMap (separableClosure F (B F)) (B F)).expChar
      (algebraMap (separableClosure F (B F)) (B F)).injective p
  refine descend ⊤ (Sep F) (fun i:ℕ => iterateFrobeniusEquiv (B F) p i) (fun _ _ _ => trivial)
    (fun _ => h _) ?_ f hf (fun _ => trivial)
  intro x _ he
  obtain ⟨n,a,ha⟩ := IsPurelyInseparable.pow_mem (separableClosure F (B F)) p x
  have hpow : x^(p^n) = x := he n
  rw [←hpow,←ha]
  exact a.property

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma conj_poly (a:G) (ha:sep F (mat a)) : BorelModel.Poly (Sep F) (MulAut.conj a) := by
  rintro ⟨b,i,j⟩
  have hi := sep_ginv ha
  let p : MvPolynomial (Z n) (Sep F) :=
      ∑ l, (∑ u, MvPolynomial.C (⟨_,ha i u⟩ : Sep F) * MvPolynomial.X (b,u,l)) *
        MvPolynomial.C (⟨_,hi l j⟩ : Sep F)
  refine ⟨_,allowed_map p,?_⟩
  intro x
  cases b <;>
    simp [p,BorelModel.pt,mat,MulAut.conj_apply,Matrix.mul_apply,←mul_assoc]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma conj_both (c:G) (hc:sep F (mat c)) :
    BorelModel.Poly (Sep F) (MulAut.conj c) ∧ BorelModel.Poly (Sep F) (MulAut.conj c).symm :=
  ⟨conj_poly c hc,conj_poly c⁻¹ (sep_ginv hc)⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma rev_split (hg:Shape G w D) (hr:Roots.Reg D h) (hint:Roots.Integral G)
    (hq:Q≤G) (c:G) (hc:sep F (mat c))
    (hQ:∀ x:G,x.val∈Q ↔ (c.val⁻¹*x.val*c.val)∈standard G (degree w h)) :
    MaxS G Q ∧ DefOver (Sep F) Q := by
  have hh: Match (MulAut.conj c) (standard G (degree w h)) Q := by
    refine ⟨fun _ hx => hx.1,hq,fun x => ?_⟩
    rw [hQ]
    change x.val ∈ _ ↔ c.val⁻¹ * (c.val*x.val*c.val⁻¹) * c.val ∈ _
    rw [←mul_assoc,←mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right]
  have hv := conj_both c hc
  have hi := int_unif hint
  exact ⟨hh.maxS hv.1 hv.2 hg.2.1 hg.2.1 (max_iff.mpr (std_max hg hr)),
         hh.defOver hv.1 hv.2 (sep_unif hi) (sep_unif (std_unif hi _))⟩
end


namespace LinCell
open scoped TensorProduct
open MvPolynomial

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
/-- An equation of a variety defined over L may be evaluated with its
coefficients and point taken through two different L-embeddings. -/
lemma mixed {A : Type} [CommRing A] {L : Subfield k} (hQ : DefOver L Q)
    (l r : k →+* A) (he : l.comp L.subtype = r.comp L.subtype)
    (p : Pol k n) (hp : BorelModel.Van Q p) {x} (hx : x ∈ Q) :
    eval₂Hom l (r ∘ BorelModel.pt x) p = 0 := by
  have hz : Ideal.span {q | BorelModel.Van Q q ∧ Allowed L q} ≤
      RingHom.ker (eval₂Hom l (r ∘ BorelModel.pt x)) := by
    apply Ideal.span_le.mpr
    intro q hq
    have h := hq.1 x hx
    obtain ⟨q',rfl⟩ := BorelModel.project hq.2
    change eval₂ l (r ∘ BorelModel.pt x) _ = 0
    rw [eval₂_map,he,← eval₂_map,eval₂_eq_eval_map,← map_eval,h,map_zero]
  exact hz (hQ p hp)

def projMat (L : Subfield k) (f : k →ₗ[L] L) (z : M k n) : M k n :=
  Matrix.of fun i j => (f (z i j)).val

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
/-- Project the entries of a point along a linear functional on the coefficient
extension. Every linear constraint on the original variety is preserved. -/
lemma project_van {L : Subfield k} (hQ : DefOver L Q)
    (f : k →ₗ[L] L) (a b : M k n) (i j : Fin n)
    (h : ∀ x ∈ Q, (a * x.val * b) i j = 0) {x} (hx : x ∈ Q) :
    (a * projMat L f x.val * b) i j = 0 := by
  let l : k →ₐ[L] (k ⊗[L] k) := Algebra.TensorProduct.includeLeft
  let r : k →ₐ[L] (k ⊗[L] k) := Algebra.TensorProduct.includeRight
  have eq : l.toRingHom.comp L.subtype = r.toRingHom.comp L.subtype := by
    ext c
    exact (l.commutes c).trans (r.commutes c).symm
  let p : Pol k n := ∑ d, ∑ e, C (a i e * b d j) * X (true,e,d)
  have hv : BorelModel.Van Q p := by
    intro z hz
    have hz' := h z hz
    simp only [Matrix.mul_apply,Finset.sum_mul] at hz'
    simp only [p,map_sum,map_mul,eval_C,eval_X,BorelModel.pt,ite_true]
    convert hz' using 1
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by ring
  have hh := mixed hQ l.toRingHom r.toRingHom eq p hv hx
  have hmul (c t : k) : l.toRingHom c * r.toRingHom t = c ⊗ₜ[L] t := by
    change c ⊗ₜ[L] (1:k) * (1:k) ⊗ₜ[L] t = _
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  change eval₂Hom l.toRingHom (r.toRingHom ∘ BorelModel.pt x)
    (∑ d, ∑ e, C (a i e * b d j) * X (true,e,d)) = 0 at hh
  have xx (d e : Fin n) :
      eval₂Hom l.toRingHom (r.toRingHom ∘ BorelModel.pt x) (X (true,e,d)) =
      r.toRingHom (x.val e d) := by
    change eval₂ _ _ _ = _
    rw [eval₂_X]
    rfl
  simp only [map_sum,map_mul (eval₂Hom l.toRingHom (r.toRingHom ∘ BorelModel.pt x)),eval₂Hom_C,xx,hmul] at hh
  let R : (k ⊗[L] k) →ₗ[L] k := (TensorProduct.rid L k).toLinearMap.comp
    (TensorProduct.map (LinearMap.id : k →ₗ[L] k) f)
  have er (a b : k) : R (a ⊗ₜ[L] b) = (f b).val * a := by
    rfl
  have hl := congrArg R hh
  simp only [map_sum,er,map_zero] at hl
  simp only [Matrix.mul_apply,Finset.sum_mul,projMat,Matrix.of_apply]
  convert hl using 1
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by ring
end LinCell

namespace LinCell
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma lower_change {u : G} (hu : Lower v (mat u)) {d : M k n} (hd : High (-v) 0 d) :
    High (-v) 1 (mat u * d * mat u⁻¹ - d) := by
  have hl := deep_of_lower hu
  have hl' : deep (-v) 1 (mat u⁻¹) := by rw [m_inv]; exact hl.inv (by decide)
  have a := ((show High (-v) 1 (mat u - 1) from hl).mul hd).mul (hl'.hi (by decide))
  have b := hd.mul (show High (-v) 1 (mat u⁻¹ - 1) from hl')
  have ha : High (-v) 1 ((mat u - 1) * d * mat u⁻¹) := by simpa only [add_zero] using a
  have hb : High (-v) 1 (d * (mat u⁻¹ - 1)) := by simpa only [zero_add] using b
  rw [show mat u * d * mat u⁻¹ - d =
    (mat u - 1) * d * mat u⁻¹ + d * (mat u⁻¹ - 1) by
      rw [sub_mul,one_mul,sub_mul,mul_sub,mul_one,sub_add_sub_cancel]]
  intro i j hij
  rw [Matrix.add_apply,ha _ _ hij,hb _ _ hij,add_zero]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma lower_unique {u : G} (hu : Lower v (mat u)) {x y : M k n}
    (h : High (-v) 1 (x - y))
    (hx : High v 0 (mat u⁻¹ * x * mat u)) (hy : High v 0 (mat u⁻¹ * y * mat u)) :
    x = y := by
  have hl := deep_of_lower hu
  have hl' : deep (-v) 1 (mat u⁻¹) := by rw [m_inv];exact hl.inv (by decide)
  have h' : High (-v) 1 (mat u⁻¹ * (x - y) * mat u) := by
    simpa only [zero_add,add_zero] using (((hl'.hi (by decide)).mul h).mul (hl.hi (by decide)))
  have z : mat u⁻¹ * (x - y) * mat u = 0 := by
    ext i j
    by_cases he : v i - v j < 0
    · rw [mul_sub,sub_mul,Matrix.sub_apply,hx i j he,hy i j he,sub_self,Matrix.zero_apply]
    exact h' _ _ (by simp only [Pi.neg_apply];omega)
  have eq := congrArg (fun t => mat u * t * mat u⁻¹) z
  apply sub_eq_zero.mp
  simpa only [m_inv, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (m_det u),
    one_mul, mul_zero, zero_mul, Matrix.mul_nonsing_inv_cancel_right _ _ (m_det u)] using eq
end LinCell

open LinCell

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
/-- In the opposite big cell an element conjugating a split Borel is determined
over the field of definition of that Borel. We project conjugated torus elements
and use uniqueness in the filtration before recovering the conjugating element. -/
lemma sep_lower {F : Type} [Field F] {n : ℕ} {G Q : Subgroup (M (B F) n)ˣ} {v : Fin n → ℤ}
    (hle : Q ≤ G) (hQ : DefOver (BorelModel.Sep F) Q) (hc : co (TcV.pts G) v)
    (u : G) (hu : Lower v (mat u))
    (he : ∀ x : G, x.val ∈ Q ↔ (u.val⁻¹ * x.val * u.val) ∈ standard G v) :
    sep F (mat u) := by
  rcases finite_or_infinite F with hF|hF
  · intro i j
    exact mem_separableClosure_iff.mpr (Algebra.IsSeparable.isSeparable F _)
  let K := BorelModel.Sep F
  have ne : (1 : B F) ∉ (⊥ : Submodule K (B F)) := by simp
  obtain ⟨l,hl,_⟩ := Submodule.exists_le_ker_of_notMem ne
  let f := (l 1)⁻¹ • l
  have hf : f 1 = 1 := by simp [f,hl]
  have fix {y : B F} (h : y ∈ K) : (f y).val = y := by
    have hm := map_smul f (⟨y,h⟩ : K) (1:B F)
    rw [hf,smul_eq_mul,mul_one] at hm
    change f (y * 1) = _ at hm
    rw [mul_one] at hm
    exact congrArg Subtype.val hm
  have up (z) (hz : z ∈ Q) : High v 0 (mat u⁻¹ * z.val * mat u) :=
    ((he ⟨z,hle hz⟩).mp hz).2
  apply RBU.sep_rad u (RPar.deep_of_lower hu)
  intro t
  let d := WY.pt (-v) (baseUnit (B F) t)
  have hd : d ∈ TcV.pts G := by
    have heq : d = WY.pt v (baseUnit (B F) t)⁻¹ := by
      unfold d WY.pt
      simp only [Pi.neg_apply,zpow_neg,inv_zpow]
    rw [heq]
    exact hc _
  obtain ⟨z,hz⟩ := m_all hd
  have hd0 (w : Fin n → ℤ) : High w 0 d := by
    intro i j hij
    exact Matrix.diagonal_apply_ne _ (fun h => (sub_neg.mp hij).ne (congrArg w h))
  have sepD (i j : Fin n) : d i j ∈ K := by
    by_cases h : i = j
    · subst j
      unfold d
      rw [WY.pt,Matrix.diagonal_apply_eq,baseUnit,←map_zpow]
      exact (separableClosure F (B F)).algebraMap_mem _
    rw [show d i j = 0 from Matrix.diagonal_apply_ne _ h]
    exact zero_mem _
  let x : G := u * z * u⁻¹
  have hx : x.val ∈ Q := by
    apply (he x).mpr
    change u.val⁻¹ * (u.val * z.val * u.val⁻¹) * u.val ∈ _
    rw [← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right]
    exact ⟨z.property,show High v 0 (mat z) by rw [hz];exact hd0 v⟩
  have hx' : mat x = mat u * d * mat u⁻¹ := by rw [←hz];rfl
  let y := projMat K f (mat x)
  have low : High (-v) 1 (y - mat x) := by
    have hv : High (-v) 1 (mat x - d) := by rw [hx']; exact lower_change hu (hd0 _)
    intro i j hij
    have hh : mat x i j = d i j := sub_eq_zero.mp (hv i j hij)
    rw [Matrix.sub_apply]
    apply sub_eq_zero.mpr
    exact fix (hh.symm ▸ sepD i j)
  have hy : High v 0 (mat u⁻¹ * y * mat u) := by
    intro i j hij
    exact project_van hQ f (mat u⁻¹) (mat u) i j (fun a ha => up a ha i j hij) hx
  have eq : y = mat x := lower_unique hu low hy (up x.val hx)
  change sep F (ad (mat u) d)
  rw [←hz,←m_conj,show mat (u*z*u⁻¹) = y from eq.symm]
  exact fun i j => (f (mat x i j)).property


section
variable {G Q:Subgroup (M (B F) n)ˣ}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma find_open (hg:Shape G w D) (hi:Roots.Integral G) (h:TcV.X r) (c:G) :
    ∃ a:G, sep F (mat a) ∧ OpenCell (degree w h) (mat c⁻¹ * mat a) := by
  by_cases hperfect : PerfectField F
  · refine ⟨c,?_,?_⟩
    · exact fun _ _ => mem_separableClosure_iff.mpr (Algebra.IsSeparable.isSeparable F _)
    rw [←m_mul,inv_mul_cancel,m_one]
    exact open_cell_one _
  have : Infinite F := by
    by_contra! hfin
    let := Fintype.ofFinite F
    exact hperfect inferInstance
  have hprime : (ringChar F).Prime := by
    apply (CharP.char_is_prime_or_zero F _).resolve_right
    intro hz
    have : CharP F 0 := hz ▸ inferInstance
    have : CharZero F := CharP.charP_to_charZero F
    exact hperfect inferInstance
  have : Fact (ringChar F).Prime := ⟨hprime⟩
  let σ : (B F ≃ₐ[F] B F) →* Equiv.Perm (Fin n) := 1
  have frame : RPar.Frame σ (TcV.pts G) (degree w h) := by
    refine ⟨gd G,hg.co _,fun _ _ => rfl,?_,?_⟩
    · intro g x hx
      exact hi.map g.toRingEquiv.toRingHom _ hx
    rw [show (σ.ker:Set (B F ≃ₐ[F] B F)) = Set.univ by ext; simp [σ]]
    exact isOpen_univ
  have frob (l:ℕ) : ∀ x∈TcV.pts G, fr (ringChar F) l x ∈ TcV.pts G := hi.map _
  obtain ⟨x,hx,hs,hop⟩ := rationalGeneric frame (ringChar F) frob hg.irr hg.closed
    (hg.co h) (fun _ _ _ _ _ t => t) (m_pt c⁻¹)
  obtain ⟨a,rfl⟩ := m_all hx
  exact ⟨a,hs.1,hop⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma in_cell (hg:Shape G w D) (hi:Roots.Integral G) (h:TcV.X r) (c:G) :
    ∃ a u b:G, sep F (mat a) ∧ Lower (degree w h) (mat u) ∧
      b.val∈standard G (degree w h) ∧ c=a*u*b := by
  obtain ⟨a,ha,hop⟩ := find_open hg hi h c
  have hx := m_pt (c⁻¹*a)
  rw [m_mul] at hx
  obtain ⟨b,hb⟩ := m_all (reduceMem (gd G) hg.closed (hg.co h) hx hop)
  refine ⟨a,(b*(c⁻¹*a))⁻¹,b,ha,?_,⟨b.property,?_⟩,by group⟩
  · rw [m_inv,m_mul,m_mul,hb]
    exact (reduce_lower hop).inv
  change High (degree w h) 0 (mat b)
  rw [hb]
  exact reduce_high _ _

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma conj_right {S:Subgroup (M (B F) n)ˣ} (a u b x:G) (hb:b.val∈S) :
    ((a*u*b).val⁻¹*x.val*(a*u*b).val∈S) ↔ ((a*u).val⁻¹*x.val*(a*u).val∈S) := by
  have ee : (a*u*b).val⁻¹*x.val*(a*u*b).val = b.val⁻¹ * ((a*u).val⁻¹*x.val*(a*u).val) * b.val := by
    rw [Subgroup.coe_mul]
    group
  rw [ee,S.mul_mem_cancel_right hb,S.mul_mem_cancel_left (S.inv_mem hb)]

def LowerStatement (G:Subgroup (M (B F) n)ˣ) (v:Fin n→ℤ) := ∀ {Q:Subgroup (M (B F) n)ˣ},
    Q ≤ G → DefOver (BorelModel.Sep F) Q → co (TcV.pts G) v →
    ∀ (u:G),Lower v (mat u) → (∀ x:G,x.val∈Q ↔ (u.val⁻¹*x.val*u.val)∈standard G v) →
    sep F (mat u)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma forward (hg:Shape G w D) (hr:Roots.Reg D h) (hi:Roots.Integral G)
    (hl:LowerStatement G (degree w h)) (hq:MaxS G Q)
    (hs:DefOver (BorelModel.Sep F) Q) :
    ∃ c:G,sep F (mat c) ∧ ∀ x:G,x.val∈Q ↔ (c.val⁻¹*x.val*c.val)∈standard G (degree w h) := by
  obtain ⟨c,hc⟩ := std_conjugate hg hr (max_iff.mp hq)
  obtain ⟨a,u,b,ha,hu,hb,rfl⟩ := in_cell hg hi h c
  have h₀ (x:G) := (hc x).trans (conj_right a u b x hb)
  obtain ⟨Q',hm⟩ := match_exists (MulAut.conj a).symm hq.1.1
  obtain ⟨pa,pb⟩ := conj_both a ha
  have hs' := hm.defOver pb pa (sep_unif (int_unif hi)) hs
  have hh (x:G) : x.val∈Q' ↔ (u.val⁻¹*x.val*u.val)∈standard G (degree w h) := by
    refine (hm.symm.iff x).trans ((h₀ _).trans ?_)
    change ((a*u).val⁻¹*(a*x*a⁻¹).val*(a*u).val ∈ _) ↔ _
    have ee : (a*u).val⁻¹*(a*x*a⁻¹).val*(a*u).val = u.val⁻¹*x.val*u.val := by
      simp only [Subgroup.coe_mul,Subgroup.coe_inv]
      group
    rw [ee]
  have hh' := hl hm.hq hs' (hg.co h) u hu hh
  exact ⟨a*u,ha.mul hh',h₀⟩
end

end GeomBorel
end

open GeomBorel BorelModel RPar RPar.Roots RBU

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem Conjectures.LanglandsBridges.V4SplitBorelSeparableConjugacy : (by
  classical
  exact
    ∀ (F:Type) [Field F],
    let B:=AlgebraicClosure F
    ∀ r:ℕ,
    let J:=Fin r
    let X:=J→ ℤ
    let pair:=fun a b:X=>∑ i,a i * b i
    ∀ (D:Finset (X × X)),
    (∀ d∈D,pair d.1 d.2=2) →
    (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) →
    (∀ d∈D,∀ e∈D,
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D) →
    (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) →
    let M:=fun (R:Type) (s:ℕ)=>Matrix (Fin s) (Fin s) R
    let Z:=fun s:ℕ=>Bool × Fin s × Fin s
    let coord:=fun {R:Type} {s:ℕ} (a b:M R s) (i:Z s) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pt:=fun {s:ℕ} (x:(M B s)ˣ)=>coord x.val x.inv
    let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
    let T:=fun {R:Type} [Field R] {s:ℕ} (w:Fin s→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i=>(ev t (w i)).val
    let pin:=fun {R:Type} [Field R] {s:ℕ} (H:Subgroup (M R s)ˣ) (m:Fin s→ X) a (t:M R s)=>t≠0 ∧
      (∀ i j,t i j≠0→ m i - m j=a) ∧
      ∀ f:MvPolynomial (Z s) R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
          (fun i=>Polynomial.C (coord (1:M R s) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model:=fun {R:Type} [Field R] {s:ℕ} (G:Subgroup (M R s)ˣ)
        (w:Fin s→ X) (D:Finset (X × X)) =>
      let van:=fun f:MvPolynomial (Z s) R =>
        ∀ g∈G,MvPolynomial.eval (coord g.val g.inv) f=0
      let root:=fun a:X=>a≠0∧∃ A,pin G w a A
      (∀ f h,van (f*h)→ van f∨van h) ∧
      (∀ g:(M R s)ˣ,(∀ f,van f→ MvPolynomial.eval (coord g.val g.inv) f=0)→ g∈G) ∧
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^s=0)→ N=⊥) ∧
      (∀ a:X,∃ e:Fin s→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔(root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i)))
    ∀ h:X,(∀ d∈D,pair d.1 h≠0) →
    ∀ (n:ℕ) (w:Fin n→X) (G:Subgroup (M B n)ˣ),
    0 < n → model G w D →
    (∃ S:Set (MvPolynomial (Z n) ℤ),∀ x,x∈G↔
      ∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom B) (pt x) f=0) →
    let deg:=fun i=>pair (w i) h
    let flag:=fun (c:G) (x:M B n)=>∀ i j,deg i < deg j → (c.val.inv*x*c.val) i j=0
    let zero:=fun (A:Subgroup (M B n)ˣ) (q:MvPolynomial (Z n) B)=>∀ x∈A,MvPolynomial.eval (pt x) q=0
    let cand:=fun (A:Subgroup (M B n)ˣ)=>A ≤ G ∧ Group.IsSolvable A ∧
      (∀ x:(M B n)ˣ,(∀ q,zero A q → MvPolynomial.eval (pt x) q=0) → x∈A) ∧
      ∀ f g,zero A (f*g) → zero A f ∨ zero A g
    ∀ Q:Subgroup (M B n)ˣ,Q ≤ G →
    (((cand Q ∧ ∀ A,cand A → Q ≤ A → A=Q) ∧
      (∀ f,zero Q f → f∈Ideal.span {q | zero Q q ∧ ∀ i,IsSeparable F (q.coeff i)})) ↔
    (∃ c:G,(∀ i j,IsSeparable F (c.val.val i j)) ∧
      (∀ x:G,x.val∈Q ↔ flag c x.val.val)))) := by
  classical
  intro F _ B r J X pair D _ _ _ _ M Z coord pt ev T pin model h hr n w G _ hg hint
    deg flag zero cand Q hq
  have hshape : Shape G w D := hg
  have hreg : Roots.Reg D h := hr
  constructor
  · rintro ⟨hs,hd⟩
    have hl : LowerStatement G (degree w h) := by
      intro A hle hdef hco u hu he
      exact GeomBorel.sep_lower hle hdef hco u hu he
    obtain ⟨c,hc,hQ⟩ := forward hshape hreg hint hl hs hd
    refine ⟨c,hc,fun x => (hQ x).trans ?_⟩
    rw [←show (∀ i j,deg i < deg j → (c.val.inv*x.val.val*c.val.val) i j = 0) =
      flag c x.val.val from rfl,←Roots.high_iff]
    exact ⟨fun hy => hy.2,fun hy => ⟨(c⁻¹*x*c).property,hy⟩⟩
  rintro ⟨c,hc,hQ⟩
  refine rev_split hshape hreg hint hq c hc (fun x => (hQ x).trans ?_)
  change (∀ i j,deg i < deg j → (c.val.inv*x.val.val*c.val.val) i j = 0) ↔ _
  rw [←Roots.high_iff]
  exact ⟨fun hy => ⟨(c⁻¹*x*c).property,hy⟩,fun hy => hy.2⟩
