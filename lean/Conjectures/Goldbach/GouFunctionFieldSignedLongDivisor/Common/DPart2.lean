import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.Common.DPart1

/- RackSpin -/
section
open Finset
open scoped Classical
namespace GFGStep
noncomputable section
open TgfqtShortProof Dwork TgfqtShortProof.Toric
open TgfqtShortProof.Toric.Table (Core)
open Descent Fibre
namespace Rack

variable {p : ℕ} [Fact p.Prime] {I J U : Type} [Fintype I] [Fintype J] [Fintype U]
variable (o : I) (σ : Equiv.Perm I) (τ : Equiv.Perm J) (ρ : Equiv.Perm U)

def moved : Axis o U J → Axis o U J → ℤ
  | .inl u => row o (ρ.symm u)
  | .inr (i,j) => col o (σ.symm i.val) (τ.symm j)

def act : Module.End ℤ (Axis o U J → ℤ) where
  toFun x := ∑ i, x i • moved o σ τ ρ i
  map_add' _ _ := by simp [add_smul,sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum,mul_smul]

theorem act_single (i : Axis o U J) : act o σ τ ρ (singleZ i) = moved o σ τ ρ i := by
  change (∑ k, singleZ i k • moved o σ τ ρ k) = _
  simp [singleZ,Pi.single_apply,ite_smul]

theorem act_row (u : U) :
    act o σ τ ρ (row o u) = row o (ρ.symm u) := act_single o σ τ ρ (.inl u)

theorem act_col (i : I) (j : J) :
    act (U:=U) o σ τ ρ (col o i j) = col o (σ.symm i) (τ.symm j) := by
  have h (k : I) (hk : k ≠ o) :
      act (U:=U) o σ τ ρ (col o k j) = col o (σ.symm k) (τ.symm j) := by
    rw [col_single o (⟨k,hk⟩ : Core o),act_single]; rfl
  by_cases he : i ≠ o
  · exact h i he
  rw [not_ne_iff] at he
  subst i
  have ha := congrArg (act (U:=U) o σ τ ρ) (sum_col (U:=U) o j)
  rw [map_sum,map_zero,← sum_col o (τ.symm j),← Equiv.sum_comp σ.symm
    (fun k => col (U:=U) o k (τ.symm j))] at ha
  rw [← add_sum_erase _ _ (mem_univ o),
      ← add_sum_erase _ (fun k => col (U:=U) o (σ.symm k) (τ.symm j)) (mem_univ o)] at ha
  have hr (k : I) (hk : k ∈ univ.erase o) := h k (mem_erase.mp hk).1
  rw [sum_congr rfl hr] at ha
  exact add_right_cancel ha

def Compatible (R : Links U I) := ∀ u i, R.rel (ρ u) (σ i) ↔ R.rel u i

variable {R : Links U I}

def tiePerm (hc : Compatible σ ρ R) : Equiv.Perm (Tie R) :=
  (Equiv.prodCongr ρ.symm σ.symm).subtypeEquiv (fun z => by
    change R.rel z.1 z.2 ↔ R.rel (ρ.symm z.1) (σ.symm z.2)
    simpa using hc (ρ.symm z.1) (σ.symm z.2))

def spin (hc : Compatible σ ρ R) : Spin (fan (J:=J) o R) where
  l := act o σ τ ρ
  e := Equiv.sumCongr ρ.symm (Equiv.prodCongr (tiePerm σ ρ hc) τ.symm)
  ray := by
    rintro (u|⟨e,j⟩)
    · exact act_row o σ τ ρ u
    change act o σ τ ρ (row o e.val.1 + col o e.val.2 j) =
      row o (ρ.symm e.val.1) + col o (σ.symm e.val.2) (τ.symm j)
    rw [map_add,act_row,act_col]

abbrev Point (p d : ℕ) [Fact p.Prime] :=
  {z : AddChar (Axis o U J → ℤ) (Bar p) // ∀ m, z (act o σ τ ρ m)^(p^d) = z m}

abbrev Alive (p d : ℕ) [Fact p.Prime] :=
  {v : V ρ p d // ∀ u, v.val u ≠ 0}

variable {o σ τ ρ} {d : ℕ} {β : J → Bar p}
section
variable (z : Point o σ τ ρ p d)

theorem row_turn (u : U) :
    z.val (row o (ρ u)) = z.val (row o u) ^ (p^d) := by
  have h : z.val (act o σ τ ρ (row o (ρ u))) ^ (p^d) = z.val (row o (ρ u)) := z.property _
  rw [act_row,Equiv.symm_apply_apply] at h
  exact h.symm

theorem col_turn (i : I) (j : J) :
    z.val (col o (σ i) (τ j)) = z.val (col o i j) ^ (p^d) := by
  have h : z.val (act o σ τ ρ (col o (σ i) (τ j))) ^ (p^d) = z.val (col o (σ i) (τ j)) :=
    z.property _
  rw [act_col,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at h
  exact h.symm

omit [Fintype U] [Fintype J] in
theorem col_product {L : Type} [Field L] (z : AddChar (Axis o U J → ℤ) L) (j : J) :
    ∏ i, z (col o i j) = 1 := by rw [← basis_sum,sum_col,AddChar.map_zero_eq_one]

def translate (t : Pts σ τ d β) : Pts σ τ d β where
  val i j := t.val i j * z.val (col o i j)
  property := by
    constructor
    · intro i j
      dsimp only
      rw [t.property.move,col_turn,mul_pow]
    intro j
    rw [prod_mul_distrib,t.property.prod,col_product,mul_one]

def weights : Alive ρ p d :=
  ⟨⟨fun u => z.val (row o u),row_turn z⟩,fun _ => char_nz z.val _⟩

def pointMap (t : Pts σ τ d β) (w : Point o σ τ ρ p d) :
    Pts σ τ d β × Alive ρ p d := (translate w t,weights w)
end

section
variable (z : AddChar (Axis o U J → ℤ) (Bar p))

omit [Fintype U] [Fintype J] in
theorem complete_col (j : J) (f : I → Bar p) (hp : ∏ i, f i = 1)
    (hc : ∀ i, i ≠ o → z (col o i j) = f i) :
    z (col o o j) = f o := by
  have hu := (col_product z j).trans hp.symm
  rw [← mul_prod_erase _ _ (mem_univ o),
    ← mul_prod_erase _ f (mem_univ o)] at hu
  have hh : ∏ i ∈ univ.erase o, f i ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    prod_ne_zero_iff.mp (hp.symm ▸ one_ne_zero) i (mem_univ _)
  have he : (∏ i ∈ univ.erase o, z (col o i j)) = ∏ i ∈ univ.erase o, f i :=
    prod_congr rfl fun i hi => hc i (mem_erase.mp hi).1
  rw [he] at hu
  exact mul_right_cancel₀ hh hu

theorem twisted_of_axis
    (hr : ∀ u, z (row o (ρ u)) = z (row o u)^(p^d))
    (hc : ∀ i j, z (col o (σ i) (τ j)) = z (col o i j)^(p^d)) :
    ∀ m, z (act o σ τ ρ m)^(p^d) = z m := by
  have hx (i : Axis o U J) :
      z (act o σ τ ρ (singleZ i)) ^ (p^d) = z (singleZ i) := by
    rcases i with u|⟨i,j⟩
    · rw [act_single,moved,← hr,Equiv.apply_symm_apply];rfl
    rw [act_single,moved,← hc,Equiv.apply_symm_apply,Equiv.apply_symm_apply,col_single]
  intro m
  conv_lhs => rw [← z_expansion m,map_sum,basis_sum,← prod_pow]
  rw [char_expansion z m]
  refine prod_congr rfl fun i _ => ?_
  rw [map_zsmul,AddChar.map_zsmul_eq_zpow,← zpow_natCast,← zpow_mul,mul_comm,
    zpow_mul,zpow_natCast,hx]
end

variable (o σ τ ρ) (t : Pts σ τ d β) (hb : ∀ j, β j ≠ 0)
include hb in
theorem point_map_surj :
    Function.Surjective (pointMap (o:=o) (ρ:=ρ) t) := by
  rintro ⟨x,y⟩
  let z₀ : Axis o U J → (Bar p)ˣ := Sum.elim
    (fun a => Units.mk0 (y.val.val a) (y.property a))
    (fun a => Units.mk0 (x.val a.1.val a.2 / t.val a.1.val a.2)
      (div_ne_zero (x.property.nz σ τ hb _ _) (t.property.nz σ τ hb _ _)))
  let z := monom z₀
  have hr (u) : z (row o u) = y.val.val u := monom_single z₀ (.inl u)
  have hc (i j) : z (col o i j) = x.val i j / t.val i j := by
    have H (k : I) (hk : k ≠ o) : z (col o k j) = x.val k j / t.val k j := by
      rw [col_single o (⟨k,hk⟩ : Core o)]
      exact monom_single z₀ _
    by_cases hi : i = o
    · subst i
      exact complete_col z j (fun k => x.val k j / t.val k j) (by
        rw [prod_div_distrib,x.property.prod,t.property.prod,div_self (hb j)]) H
    exact H i hi
  have ht : ∀ m, z (act o σ τ ρ m)^(p^d) = z m := by
    apply twisted_of_axis z
    · intro u;rw [hr,hr,move]
    intro i j;rw [hc,hc,x.property.move,t.property.move,div_pow]
  refine ⟨⟨z,ht⟩,Prod.ext (Subtype.ext ?_) ?_⟩
  · funext i j
    change t.val i j * z (col o i j) = x.val i j
    rw [hc,mul_div_cancel₀ _ (t.property.nz σ τ hb _ _)]
  exact Subtype.ext (Subtype.ext (funext hr))

include hb in
theorem point_map_inj : Function.Injective (pointMap (o:=o) (ρ:=ρ) t) := by
  intro z w h
  have hh : translate z t = translate w t := congrArg Prod.fst h
  have he : weights z = weights w := congrArg Prod.snd h
  have hc (i j) : z.val (col o i j) = w.val (col o i j) :=
    mul_left_cancel₀ (t.property.nz σ τ hb i j)
      (congrFun (congrFun (congrArg Subtype.val hh) i) j)
  have hr (u : U) : z.val (row o u) = w.val (row o u) :=
    congrFun (congrArg (fun v : Alive ρ p d => v.val.val) he) u
  apply Subtype.ext
  apply AddChar.ext
  intro m
  rw [char_expansion z.val,char_expansion w.val]
  refine prod_congr rfl ?_
  rintro (u|⟨i,j⟩) _
  · exact congrArg (· ^ _) (hr u)
  rw [← col_single,hc]

def correspondence (hc : Compatible σ ρ R) (hb : ∀ j, β j ≠ 0) :
    (spin o σ τ ρ hc).Points p (p^d) ≃ Pts σ τ d β × Alive ρ p d :=
  ((spin o σ τ ρ hc).torusEquiv p (p^d)).trans (Equiv.ofBijective (pointMap t)
    ⟨point_map_inj o σ τ ρ t hb,point_map_surj o σ τ ρ t hb⟩)

def eval (R : Links U I) (a : U → Bar p) (c : U → I → J → Bar p)
    (x : I → J → Bar p) (u : U) :=
  a u + ∑ i, ∑ j, if R.rel u i then c u i j * x i j else 0

variable (a : U → Bar p) (c : U → I → J → Bar p) (hc : Compatible σ ρ R)

theorem shift_coeff (ha : invariant ρ (p^d) a)
    (hg : ∀ u i j, c (ρ u) (σ i) (τ j) = c u i j ^ (p^d)) :
    (spin o σ τ ρ hc).valid (coeff a c t.val) (p^d) := by
  rintro (u|⟨e,j⟩)
  · change a (ρ.symm u) ^ (p^d) = a u
    rw [← ha,Equiv.apply_symm_apply]
  change (c (ρ.symm e.val.1) (σ.symm e.val.2) (τ.symm j) *
      t.val (σ.symm e.val.2) (τ.symm j))^(p^d) =
    c e.val.1 e.val.2 j * t.val e.val.2 j
  rw [mul_pow,← hg,← t.property.move,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

theorem phase_rays (z : Point o σ τ ρ p d) :
    (∑ e, coeff (R:=R) a c t.val e * z.val (term o R e)) =
      Descent.value (eval R a c (translate z t).val) (weights z).val.val := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  have ht := tie_sum R
    (f:=fun e => ∑ j, coeff a c t.val (.inr (e,j)) * z.val (term o R (.inr (e,j))))
    (g:=fun u i => ∑ j, if R.rel u i then z.val (row o u) *
      (c u i j * (translate z t).val i j) else 0)
    (fun e => sum_congr rfl fun j _ => by
      rw [ite_eq_left e.property,coeff,term,AddChar.map_add_eq_mul]
      change _ = z.val (row o e.val.1) *
        (c e.val.1 e.val.2 j * (t.val e.val.2 j * z.val (col o e.val.2 j)))
      ring) (fun u i h => by simp [h])
  rw [ht]
  simp only [Descent.value,eval,mul_add,Finset.mul_sum,sum_add_distrib,coeff,term,
    weights,mul_ite,mul_zero,mul_comm (a _)]

theorem phase (hb : ∀ j, β j ≠ 0) (x : (spin o σ τ ρ hc).Points p (p^d)) :
    let e := correspondence o σ τ ρ t hc hb x
    ∑ j, (spin o σ τ ρ hc).strand (coeff a c t.val) x j =
      Descent.value (eval R a c e.1.val) e.2.val.val := by
  let z : Point o σ τ ρ p d := (spin o σ τ ρ hc).torusEquiv _ _ x
  exact phase_rays o σ τ ρ t a c (R:=R) z

def wave (R : Links U I) (a : U → Bar p) (c : U → I → J → Bar p)
    (β : J → Bar p) (d : ℕ) [NeZero d] (ψ : Bar p → ℂ) :=
  ∑ x : Pts σ τ d β, ∑ y : Alive ρ p d, ψ (Descent.value (eval R a c x.val) y.val.val)

include hb in
theorem as_wave [NeZero d] (ι : ℂ_[p] ≃+* ℂ) (ψ : Bar p → ℂ) :
    (spin o σ τ ρ hc).rawSum (coeff a c t.val) ψ (p^d) = wave σ τ ρ R a c β d ψ := by
  let _ := (spin o σ τ ρ hc).enumerate ι (NeZero.pos d)
  rw [Spin.rawSum,finsum_eq_sum_of_fintype,wave,← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (correspondence o σ τ ρ t hc hb) _ _ fun x =>
    congrArg ψ (phase o σ τ ρ t a c hc hb x)

include hb t hc in
theorem wave_bound [Nontrivial I] [NeZero d] (ι : ℂ_[p] ≃+* ℂ) (ho : Odd p)
    (ha : invariant ρ (p^d) a)
    (hg : ∀ u i j, c (ρ u) (σ i) (τ j) = c u i j ^ (p^d))
    (hz : ∀ e, (padicResidueLift p ∘ coeff (R:=R) a c t.val) e ≠ 0)
    (hn : (fan o R).ND (padicResidueLift p ∘ coeff a c t.val)) :
    ‖wave σ τ ρ R a c β d (charAt ι d)‖ ≤
      (fan o R (J:=J)).bound * Real.sqrt ((p^d:ℕ):ℝ) ^ Fintype.card (Axis o U J) := by
  have : Nonempty (Key R J) := ⟨.inl (R.cover o).choose⟩
  rw [← as_wave o σ τ ρ t hb a c hc ι]
  exact (spin o σ τ ρ hc).raw_bound _ ι (NeZero.pos d) (shift_coeff o σ τ ρ t a c hc ha hg)
    ho (integral o R) (term_injective o R) (fun e => (map_ne_zero _).mp (hz e)) hn (marking o R)

end Rack

end
end GFGStep
end

/- WeightSupport -/
section
open Finset
open scoped Classical
namespace GFGStep
noncomputable section
open TgfqtShortProof Dwork TgfqtShortProof.Toric
open Descent Fibre
namespace Routing

variable {p : ℕ} [Fact p.Prime] {U : Type} [Fintype U] (ρ : Equiv.Perm U)
variable {d : ℕ}

abbrev Parts := {s : Finset U // ∀ u, ρ u ∈ s ↔ u ∈ s}

def action (s : Parts ρ) : Equiv.Perm ↥s.val := ρ.subtypeEquiv fun u => (s.property u).symm

def region (z : V ρ p d) : Parts ρ :=
  ⟨Part.support z.val,fun u => by
    have hq : p^d ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    simp only [Part.support,mem_filter,mem_univ,true_and,move,ne_eq,pow_eq_zero_iff hq]⟩

def addZeros (s : Parts ρ) (y : Rack.Alive (action ρ s) p d) : V ρ p d :=
  let f (u : ↥s.val) : {x : Bar p // x ≠ 0} := ⟨y.val.val u,y.property u⟩
  ⟨Part.fill s.val f,fun u => by
    by_cases hu : u ∈ s.val
    · rw [Part.fill_apply f ⟨u,hu⟩,Part.fill_apply f ⟨ρ u,(s.property _).mpr hu⟩]
      exact y.val.property ⟨u,hu⟩
    rw [Part.zero_of f hu,Part.zero_of f (mt (s.property u).mp hu),
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]⟩

omit [Fintype U] in
theorem addZeros_val (s : Parts ρ) (y : Rack.Alive (action ρ s) p d) (u : ↥s.val) :
    (addZeros ρ s y).val u.val = y.val.val u := by
  simp [addZeros,Part.fill,u.property]

theorem region_addZeros (s : Parts ρ) (y : Rack.Alive (action ρ s) p d) :
    region ρ (addZeros ρ s y) = s := Subtype.ext (Part.support_fill (fun u : ↥s.val =>
      (⟨y.val.val u,y.property u⟩ : {x : Bar p // x ≠ 0})))

omit [Fintype U] in
theorem addZeros_off (s : Parts ρ) (y : Rack.Alive (action ρ s) p d) {u : U}
    (hu : u ∉ s.val) : (addZeros ρ s y).val u = 0 := by simp [addZeros,Part.fill,hu]

def equiv (p d : ℕ) [Fact p.Prime] :
    (Σ s : Parts ρ, Rack.Alive (action ρ s) p d) ≃ V ρ p d :=
  Equiv.ofBijective (fun t => addZeros ρ t.1 t.2) (by
    constructor
    · rintro ⟨s,x⟩ ⟨t,y⟩ he
      change addZeros ρ s x = addZeros ρ t y at he
      have h : s = t := (region_addZeros ρ s x).symm.trans
        ((congrArg (region ρ) he).trans (region_addZeros ρ t y))
      subst t
      have hx : x = y := by
        refine Subtype.ext (Subtype.ext (funext fun u => ?_))
        rw [← addZeros_val ρ s x,← addZeros_val ρ s y,he]
      rw [hx]
    intro z
    let s := region ρ z
    let y : Rack.Alive (action ρ s) p d :=
      ⟨⟨fun i => z.val i.val,fun i => z.property i.val⟩,fun i => (mem_filter.mp i.property).2⟩
    refine ⟨⟨s,y⟩,Subtype.ext (funext fun u => ?_)⟩
    change (addZeros ρ s y).val u = z.val u
    by_cases hu : u ∈ s.val
    · exact addZeros_val ρ s y ⟨u,hu⟩
    rw [addZeros_off ρ s y hu]
    by_contra h
    exact hu (mem_filter.mpr ⟨mem_univ _,Ne.symm h⟩))

theorem value_trim (s : Parts ρ) (y : Rack.Alive (action ρ s) p d)
    (x : U → Bar p) :
    value x (addZeros ρ s y).val = value (fun u : ↥s.val => x u.val) y.val.val := by
  rw [value,value,← Fintype.sum_subset (s:=s.val) (f:=fun u =>
      (addZeros ρ s y).val u * x u) (fun u hu => by_contra fun h =>
        hu (by rw [addZeros_off ρ s y h,zero_mul])),← sum_coe_sort]
  exact sum_congr rfl fun u _ => by rw [addZeros_val]

theorem partition [NeZero d] (x : U → Bar p) (ψ : Bar p → ℂ) :
    (∑ z : V ρ p d, ψ (value x z.val)) =
    ∑ s : Parts ρ, ∑ y : Rack.Alive (action ρ s) p d,
      ψ (value (fun u : ↥s.val => x u.val) y.val.val) := by
  rw [← Equiv.sum_comp (equiv ρ p d) (fun z => ψ (value x z.val)),Fintype.sum_sigma]
  exact sum_congr rfl fun s _ => sum_congr rfl fun y _ => congrArg ψ (value_trim ρ s y x)

variable {x : U → Bar p} (hx : invariant ρ (p^d) x) (ι : ℂ_[p] ≃+* ℂ)

include hx in
theorem fixed (hd : 1 ≤ d) (y : V ρ p d) : value x y.val ∈ FqSubfield p d 1 :=
  (fixed_std hd).mpr (value_fixed ρ hx y.property)

def character (hd : 1 ≤ d) : AddChar (V ρ p d) ℂ where
  toFun y := charAt ι d (value x y.val)
  map_zero_eq_one' := by simp [value,Table.at_zero]
  map_add_eq_mul' y z := by
    let a (y : V ρ p d) : Ext p d 1 := ⟨_,fixed ρ hx hd y⟩
    have he : a (y+z) = a y + a z := Subtype.ext (by simp [a,value,add_mul,sum_add_distrib])
    change charAt ι d (a (y+z)).val = charAt ι d (a y).val * charAt ι d (a z).val
    rw [charAt_val,charAt_val,charAt_val,he,AddChar.map_add_eq_mul]

include hx in
theorem nontrivial (hd : 1 ≤ d) (hn : ¬∀ u, x u = 0) : character ρ hx ι hd ≠ 1 := by
  intro he
  apply Spin.nontriv ι d 1
  apply AddChar.ext
  intro a
  obtain ⟨w,hw⟩ := value_onto ρ hd hx (not_forall.mp hn) a
  have ht := DFunLike.congr_fun he w
  rw [one_apply] at ht ⊢
  change charAt ι d (value x w.val) = 1 at ht
  rw [hw,charAt_val] at ht
  exact ht

include hx in
theorem orthogonal [NeZero d] :
    (∑ y : V ρ p d, charAt ι d (value x y.val)) =
    if ∀ u, x u = 0 then (((p^d)^Fintype.card U : ℕ) : ℂ) else 0 := by
  split
  · next h => simp [value,h,Table.at_zero,card_V]
  next hn => exact AddChar.sum_eq_zero_of_ne_one (nontrivial ρ hx ι (NeZero.pos d) hn)

variable {X : Type} [Fintype X] [NeZero d]

def layer (s : Parts ρ) (e : X → U → Bar p) :=
  ∑ x, ∑ y : Rack.Alive (action ρ s) p d,
    charAt ι d (value (fun u : ↥s.val => e x u.val) y.val.val)

def satisfy (e : X → U → Bar p) := univ.filter fun x => ∀ u, e x u = 0

theorem layer_sum (e : X → U → Bar p) (he : ∀ x, invariant ρ (p^d) (e x)) :
    (∑ s : Parts ρ, layer (d:=d) ρ ι s e) =
      ((satisfy e).card : ℂ) * (((p^d)^Fintype.card U : ℕ) : ℂ) := by
  unfold layer
  rw [sum_comm]
  simp_rw [← partition ρ _ (charAt ι d)]
  rw [sum_congr rfl (fun x _ => orthogonal ρ (he x) ι)]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

variable {Y : Type} [Fintype Y]
omit [Fintype U] in
theorem layer_same (s : Parts ρ) (e : X → U → Bar p) (f : Y → U → Bar p)
    (g : X ≃ Y) (he : ∀ x u, u ∈ s.val → e x u = f (g x) u) :
    layer (d:=d) ρ ι s e = layer (d:=d) ρ ι s f := by
  apply Fintype.sum_equiv g
  intro x
  have h : (fun u : ↥s.val => e x u.val) = (fun u : ↥s.val => f (g x) u.val) :=
    funext fun u => he x u.val u.property
  simp only [h]

variable {I J : Type} [Fintype I] [Fintype J] (σ : Equiv.Perm I) (τ : Equiv.Perm J)
variable {β γ : J → Bar p}

theorem resting (s : Parts σ) (hs : s.val.Nonempty) (hd : 1 ≤ d)
    (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0) :
    ∃ x : Pts σ τ d β, ∀ i ∉ s.val, ∀ j, x.val i j = 1 := by
  obtain ⟨o,ho⟩ := hs
  obtain ⟨t⟩ := points_ex (action σ s) τ ⟨o,ho⟩ hd hβ hb
  let x (i : I) (j : J) := if hi : i ∈ s.val then t.val ⟨_,hi⟩ j else 1
  have he (i : ↥s.val) (j) : x i.val j = t.val i j := by simp [x,i.property]
  have hn (i) (hi : i ∉ s.val) (j) : x i j = 1 := dite_eq_right hi
  refine ⟨⟨x,⟨?_,?_⟩⟩,hn⟩
  · intro i j
    by_cases hi : i ∈ s.val
    · rw [he ⟨i,hi⟩,he ⟨σ i,(s.property _).mpr hi⟩]
      exact t.property.move ⟨i,hi⟩ j
    rw [hn _ hi,hn _ (mt (s.property i).mp hi),one_pow]
  intro j
  rw [← Fintype.prod_subset (s:=s.val) (f:=fun i => x i j)
    (fun i h => by_contra fun hi => h (hn i hi j)),← prod_coe_sort]
  simp only [he,t.property.prod]

theorem resting_equiv (s : Parts σ) (hs : s.val.Nonempty) (hd : 1 ≤ d)
    (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0)
    (hγ : invariant τ (p^d) γ) (hg : ∀ j, γ j ≠ 0) :
    ∃ g : Pts σ τ d β ≃ Pts σ τ d γ, ∀ x i, i ∉ s.val → (g x).val i = x.val i := by
  obtain ⟨u,hu⟩ := resting σ τ s hs hd hβ hb
  obtain ⟨v,hv⟩ := resting σ τ s hs hd hγ hg
  refine ⟨fibreEquiv σ τ u v hb hg,fun x i hi => funext fun j => ?_⟩
  change x.val i j / u.val i j * v.val i j = _
  rw [hu i hi,hv i hi,div_one,mul_one]

end Routing

end
end GFGStep
end

/- TraceChart -/
section
open Finset
open scoped Classical
namespace GFGStep
noncomputable section
open TgfqtShortProof.Toric
open TgfqtShortProof.Toric.Table
variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable {I J : Type} [Fintype I] [Fintype J] {W : IntermediateField k K}
variable {α : J → K}
open Polynomial TgfqtShortProof.ProductFiber

variable {β : J → K} {b : K}

variable {B : Type} [Fintype B] {c : I → B → Option J → K} {h : I → J → K}

namespace Board
variable {S : Finset (Option (I × B))} {o : I}

def index (i : I) (a : Option B) : Option (I × B) := a.map (fun x => (i,x))
def adheres (u : Option (I × B)) (i : I) : Prop :=
  ∃ a : Option B, u = index i a
def Cover (S : Finset (Option (I × B))) : Prop := ∀ i, ∃ u ∈ S, adheres u i

def links (hs : Cover S) : Rack.Links ↥S I where
  rel u i := adheres u.val i
  cover i := by
    obtain ⟨u,hu,h⟩ := hs i
    exact ⟨⟨u,hu⟩,h⟩

def origin (α : J → K) (b : K) (c : I → B → Option J → K) (h : I → J → K)
    (u : ↥S) : K :=
  match u.val with
  | none => traceIntercept α h b
  | some (i,x) => c i x none

def entry (c : I → B → Option J → K) (h : I → J → K)
    (u : ↥S) (i : I) (j : J) : K :=
  match u.val with
  | none => h i j
  | some (_,x) => c i x (some j)

variable {hs : Cover S} {t : I → J → K} {χ : AddChar (Rack.Lattice o (links hs) J) K}

def active (χ : AddChar (Rack.Lattice o (links hs) J) K)
    (t : I → J → K) (i : I) (a : Option B) (j : Option J) : K :=
  if ha : index i a ∈ S then Rack.value χ t ⟨_,ha⟩ i j else 0

def common (χ : AddChar (Rack.Lattice o (links hs) J) K) : K :=
  if ha : none ∈ S then Rack.yValue χ ⟨_,ha⟩ else 0

omit [Fintype B] in
theorem same (i : I) : active χ t i none none = common χ := by
  by_cases hn : none ∈ S <;> simp [active,index,common,Rack.value,hn]

omit [Fintype B] in
theorem rank (i : I) (a d : Option B) (j l : Option J) :
    active χ t i a j * active χ t i d l = active χ t i a l * active χ t i d j := by
  by_cases ha : index i a ∈ S
  · by_cases hd : index i d ∈ S
    · simp only [active,dite_eq_left ha,dite_eq_left hd]
      exact Rack.value_rank χ t ⟨a,rfl⟩ ⟨d,rfl⟩ _ _
    simp [active,hd]
  simp [active,ha]

omit [Fintype B] in
theorem product (ht : ∀ j, (∏ i, t i j) = β j) (a : I → Option B) (j : J) :
    (∏ i, active χ t i (a i) (some j)) = β j * ∏ i, active χ t i (a i) none := by
  by_cases ha : ∀ i, index i (a i) ∈ S
  · simp only [active,dite_eq_left (ha _)]
    rw [Rack.value_prod χ t (fun i => ⟨_,ha i⟩) (fun i => ⟨a i,rfl⟩),ht]
    rfl
  push Not at ha
  obtain ⟨i,hi⟩ := ha
  have h0 (l) : (∏ i, active χ t i (a i) l) = 0 :=
    prod_eq_zero (mem_univ i) (dite_eq_right hi)
  rw [h0,h0,mul_zero]

omit [Fintype B] in
theorem active_mem {i : I} {a : Option B} (ha : index i a ∈ S) (l : Option J) :
    active χ t i a l = Rack.value χ t ⟨_,ha⟩ i l := dite_eq_left ha

omit [Fintype B] in
theorem off {k i : I} {x : B} {ha : some (i,x) ∈ S} (hk : k ≠ i) (j : J) :
    Rack.value χ t ⟨_,ha⟩ k (some j) = 0 := by
  apply Rack.value_off
  rintro ⟨_|d,h⟩
  · contradiction
  exact hk (congrArg Prod.fst (Option.some.inj h.symm))

omit [Fintype B] in
theorem balance (st : stationary (Rack.fan o (links hs))
    (Rack.coeff (origin α b c h) (entry c h) t) χ) (i : I) (x : B) :
    (∑ l, c i x l * active χ t i (some x) l) = 0 := by
  by_cases hx : some (i,x) ∈ S
  · have hr := Rack.station_u st ⟨_,hx⟩
    rw [sum_eq_single_of_mem i (mem_univ i)] at hr
    · rw [Fintype.sum_option]
      simp only [active_mem (i:=i) (a:=some x) hx]
      exact hr
    intro k _ hk
    exact sum_eq_zero fun j _ => by rw [off hk,mul_zero]
  simp [active,index,hx]

omit [Fintype B] in
theorem total (st : stationary (Rack.fan o (links hs))
    (Rack.coeff (origin α b c h) (entry c h) t) χ) :
    traceIntercept α h b * common χ + ∑ i, ∑ j, h i j * active χ t i none (some j) = 0 := by
  by_cases hn : none ∈ S
  · have hr := Rack.station_u st ⟨_,hn⟩
    simp only [common,dite_eq_left hn,active_mem (a:=none) (i:=_) hn]
    exact hr
  simp [common,active,index,hn]

omit [Fintype B] in
theorem extend_sum {A : Type} [Fintype A] (s : Finset A) (f : ↥s → K) (g : A → K)
    (ha : ∀ u : ↥s, f u = g u.val) (hb : ∀ i ∉ s, g i = 0) :
    (∑ i, f i) = ∑ i, g i := by
  rw [sum_congr rfl (fun u _ => ha u),sum_coe_sort]
  exact Fintype.sum_subset fun i hi => by_contra fun h => hi (hb i h)

theorem field (i : I) (j : J) :
    (∑ u, entry c h u i j * Rack.value χ t u i (some j)) =
      ∑ a, extensionRow (c i) (h i) a j * active χ t i a (some j) := by
  let f (a : Option B) := extensionRow (c i) (h i) a j * active χ t i a (some j)
  let g : Option (I × B) → K
    | none => f none
    | some (k,x) => if k=i then f (some x) else 0
  rw [extend_sum S _ g]
  · rw [Fintype.sum_option,Fintype.sum_option,Fintype.sum_prod_type]
    simp [g,f]
  · rintro ⟨_|⟨k,x⟩,ht⟩
    · simp only [g,f,active_mem (a:=none) (i:=i) ht]
      rfl
    by_cases hk : k = i
    · subst k
      simp only [g,f,ite_true,active_mem (a:=some x) (i:=i) ht]
      rfl
    rw [off (Ne.symm hk),mul_zero]
    simp [g,hk]
  rintro (_|⟨k,x⟩) ht
  · simp [g,f,active,index,ht]
  by_cases hk : k=i
  · subst k; simp [g,f,active,index,ht]
  simp [g,hk]

def stress (ht : ∀ j, (∏ i, t i j) = β j) (st : stationary (Rack.fan o (links hs))
    (Rack.coeff (origin α b c h) (entry c h) t) χ) : TableStress α β b c h where
  s := active χ t
  u := common χ
  same := same
  rank := rank
  prod := product ht
  balance := balance st
  intercept := total st
  flux i j := ∑ u, entry c h u i j * Rack.value χ t u i (some j)
  flow := Rack.station_i st
  field := field

omit [Fintype B] in
theorem visible {u : ↥S} {i : I} (ha : adheres u.val i) (l : Option J) :
    ∃ a, active χ t i a l = Rack.value χ t u i l := by
  obtain ⟨a,h⟩ := ha
  have ht : index i a ∈ S := h ▸ u.property
  refine ⟨a,?_⟩
  rw [active_mem ht,show (⟨_,ht⟩ : ↥S) = u from Subtype.ext h.symm]

omit [Fintype B] [Fintype I] in
theorem attached (o : I) (u : ↥S) : ∃ i, adheres u.val i := by
  rcases u with ⟨_|⟨i,x⟩,hu⟩
  · exact ⟨o,none,rfl⟩
  exact ⟨i,some x,rfl⟩

theorem nondegenerate (o : I) (hs : Cover S) (ht : ∀ j, (∏ i, t i j) = β j)
    (hp : TracePerfect α β b c h) (hc : ∀ i x, Line α (c i x)) (hz : ∀ j, β j ≠ 0) :
    (Rack.fan o (links hs)).ND (Rack.coeff (origin α b c h) (entry c h) t) := by
  intro f h0 hm hh
  let χ : AddChar (Rack.Lattice o (links hs) J) K := ⟨f,h0,hm⟩
  have st : stationary (Rack.fan o (links hs))
      (Rack.coeff (origin α b c h) (entry c h) t) χ := hh
  have he (u : ↥S) (i : I) (ha : adheres u.val i) (l : Option J) :
      Rack.value χ t u i l = 0 := by
    obtain ⟨a,hx⟩ := visible (χ:=χ) (t:=t) ha l
    rw [← hx]
    exact (stress ht st).zero hp hc hz _ _ _
  rintro (u|⟨e,j⟩)
  · obtain ⟨i,hi⟩ := attached o u
    exact he u i hi none
  have hx := he _ _ e.property (some j)
  rw [Rack.value,dite_eq_left e.property] at hx
  have hn : t e.val.2 j ≠ 0 := prod_ne_zero_iff.mp ((ht j).symm ▸ hz j) e.val.2 (mem_univ _)
  exact (mul_eq_zero.mp hx).resolve_left hn

theorem nonzero (hs : Cover S) (ht : ∀ j, (∏ i, t i j) = β j)
    (hp : TracePerfect α β b c h) (hz : ∀ j, β j ≠ 0) (e : Rack.Key (links hs) J) :
    Rack.coeff (origin α b c h) (entry c h) t e ≠ 0 := by
  rcases e with u|⟨e,j⟩
  · rcases u with ⟨_|⟨i,x⟩,hu⟩
    · exact hp.intercept
    exact hp.simple.nz i x none
  refine mul_ne_zero ?_ (prod_ne_zero_iff.mp ((ht j).symm ▸ hz j) e.val.2 (mem_univ _))
  rcases e with ⟨⟨⟨_|⟨k,x⟩,hu⟩,i⟩,h⟩
  · exact hp.coeff i j
  exact hp.simple.nz i x (some j)

end Board

end
end GFGStep
end

/- BoardSums -/
section
open Finset
open scoped Classical
namespace GFGStep
noncomputable section
open TgfqtShortProof Dwork TgfqtShortProof.Toric
open Descent Fibre Table Routing
namespace Board

variable {p : ℕ} [Fact p.Prime] {d : ℕ}
variable {I B J : Type} [Fintype I] [Fintype B] [Fintype J]
variable (σ : Equiv.Perm I) (τ : Equiv.Perm J)
variable {α β γ : J → Bar p} {b : Bar p}
variable {c : I → B → Option J → Bar p} {h : I → J → Bar p}

def turn (B : Type) := Equiv.optionCongr (Equiv.prodCongr σ (Equiv.refl B))

omit [Fintype I] [Fintype B] in
theorem turn_index (i : I) (a : Option B) :
    turn σ B (index i a) = index (σ i) a := by cases a <;> rfl

omit [Fintype I] [Fintype B] in
theorem turn_adheres (u : Option (I × B)) (i : I) :
    adheres (turn σ B u) (σ i) ↔ adheres u i := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,(turn σ B).injective (ha.trans (turn_index σ i a).symm)⟩
  rintro ⟨a,rfl⟩
  exact ⟨a,turn_index σ i a⟩

variable (s : Parts (turn σ B))

omit [Fintype I] [Fintype B] in
theorem compatible (hs : Cover s.val) :
    Rack.Compatible σ (action (turn σ B) s) (links hs) := fun u i => turn_adheres σ u.val i

def restingRows : Parts σ :=
  ⟨univ.filter (fun i => ∀ a : Option B, index i a ∉ s.val),fun i => by
    simp only [mem_filter,mem_univ,true_and,← turn_index,s.property]⟩

theorem resting_nonempty (hs : ¬Cover s.val) : (restingRows σ s).val.Nonempty := by
  unfold Cover at hs
  push Not at hs
  obtain ⟨i,hi⟩ := hs
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,fun a ha => hi _ ha ⟨a,rfl⟩⟩⟩

def equations (α : J → Bar p) (b : Bar p)
    (c : I → B → Option J → Bar p) (h : I → J → Bar p)
    (x : Pts σ τ d β) : Option (I × B) → Bar p
  | none => traceIntercept α h b + ∑ i, ∑ j, h i j * x.val i j
  | some (i,a) => evalLine c x.val a i

variable [NeZero d]

theorem lost (hs : ¬Cover s.val) (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0)
    (hγ : invariant τ (p^d) γ) (hg : ∀ j, γ j ≠ 0) (ι : ℂ_[p] ≃+* ℂ) :
    Routing.layer (d:=d) (turn σ B) ι s (equations (β:=β) (d:=d) σ τ α b c h) =
    Routing.layer (d:=d) (turn σ B) ι s (equations (β:=γ) (d:=d) σ τ α b c h) := by
  obtain ⟨g,he⟩ := resting_equiv σ τ _ (resting_nonempty σ s hs) (NeZero.pos d) hβ hb hγ hg
  apply layer_same _ _ _ _ _ g
  rintro x (_|⟨i,a⟩) hu
  · exact False.elim (hs fun i => ⟨none,hu,none,rfl⟩)
  have hn : i ∉ (restingRows σ s).val := fun hi => (mem_filter.mp hi).2 (some a) hu
  simp only [equations,evalLine,he x i hn]

structure Aligned (d : ℕ) (α : J → Bar p) (b : Bar p) (c : I → B → Option J → Bar p)
    (h : I → J → Bar p) : Prop where
  nodes : invariant τ (p^d) α
  trace : b ^ (p^d) = b
  lines : follows σ τ (p^d) c
  row : ∀ i j, h (σ i) (τ j) = h i j ^ (p^d)

variable {σ τ s} (H : Aligned σ τ d α b c h)

omit [NeZero d] [Fintype B] in
include H in
theorem intercept_fixed :
    traceIntercept α h b ^ (p^d) = traceIntercept α h b := by
  unfold traceIntercept
  rw [sub_pow_char_pow,H.trace,sum_pow_char_pow,
    ← Equiv.sum_comp σ (fun i => ∑ j, α j * h i j)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_pow_char_pow,← Equiv.sum_comp τ (fun j => α j * h (σ i) j)]
  simp only [mul_pow,H.row,H.nodes _]

omit [NeZero d] [Fintype B] in
include H in
theorem equation_fixed (x : Pts σ τ d β) :
    invariant (turn σ B) (p^d) (equations σ τ α b c h x) := by
  rintro (_|⟨i,a⟩)
  · change traceIntercept α h b + ∑ i, ∑ j, h i j * x.val i j =
      (traceIntercept α h b + ∑ i, ∑ j, h i j * x.val i j) ^ (p^d)
    rw [add_pow_char_pow,intercept_fixed H,sum_pow_char_pow,
      ← Equiv.sum_comp σ (fun i => ∑ j, h i j * x.val i j)]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [sum_pow_char_pow,← Equiv.sum_comp τ (fun j => h (σ i) j * x.val (σ i) j)]
    simp only [mul_pow,H.row,x.property.move _ _]
  exact shift_line σ τ x c H.lines a i

omit [NeZero d] [Fintype B] in
include H in
theorem origin_fixed (s : Parts (turn σ B)) :
    invariant (action (turn σ B) s) (p^d) (origin α b c h) := by
  rintro ⟨_|⟨i,a⟩,hu⟩
  · exact (intercept_fixed H).symm
  exact H.lines i a none

omit [NeZero d] [Fintype B] [Fintype I] [Fintype J] in
include H in
theorem entry_fixed (s : Parts (turn σ B)) (u : ↥s.val) (i : I) (j : J) :
    entry c h (action (turn σ B) s u) (σ i) (τ j) = entry c h u i j ^ (p^d) := by
  rcases u with ⟨_|⟨k,a⟩,hu⟩
  · exact H.row i j
  exact H.lines i a (some j)

omit [Fintype B] [NeZero d] in
theorem eval_equation (hs : Cover s.val) (x : Pts σ τ d β) (u : ↥s.val) :
    Rack.eval (links hs) (origin α b c h) (entry c h) x.val u =
      equations σ τ α b c h x u.val := by
  rcases u with ⟨_|⟨i,a⟩,hu⟩
  · have h₀ (k : I) : (links hs).rel ⟨_,hu⟩ k := ⟨none,rfl⟩
    simp only [Rack.eval,h₀,ite_true]
    rfl
  rw [Rack.eval,sum_eq_single_of_mem i (mem_univ i)]
  · have h₀ : (links hs).rel ⟨_,hu⟩ i := ⟨some a,rfl⟩
    simp only [h₀,ite_true]
    rfl
  intro k _ hk
  have hn : ¬(links hs).rel ⟨_,hu⟩ k := by
    rintro ⟨_|l,hl⟩
    · contradiction
    exact hk (congrArg Prod.fst (Option.some.inj hl.symm))
  simp [hn]

omit [Fintype B] in
theorem layer_eq (hs : Cover s.val) (ι : ℂ_[p] ≃+* ℂ) :
    Routing.layer (d:=d) (turn σ B) ι s (equations (β:=β) (d:=d) σ τ α b c h) =
    Rack.wave σ τ (action (turn σ B) s) (links hs)
      (origin α b c h) (entry c h) β d (charAt ι d) := by
  apply sum_congr rfl
  intro x _
  have he : (fun u : ↥s.val => equations σ τ α b c h x u.val) =
      Rack.eval (links hs) (origin α b c h) (entry c h) x.val :=
    funext fun u => (eval_equation hs x u).symm
  simp only [he]

variable {K : Type} [Field K] (f : Bar p →+* K)

omit [Fintype I] [Fintype B] in
theorem line_lift (hc : ∀ i u, Line α (c i u)) (i : I) (a : B) :
    Line (f ∘ α) (transport f c i a) := by
  constructor
  · simp only [transport,Function.comp_apply,← map_sum,(hc i a).zero,map_zero]
  simp only [transport,Function.comp_apply,(hc i a).origin,map_sum,map_mul]

omit [Fintype B] in
theorem lift_coeff (hs : Cover s.val) (t : I → J → Bar p) :
    f ∘ Rack.coeff (R:=links hs) (origin α b c h) (entry c h) t =
      Rack.coeff (origin (f ∘ α) (f b) (transport f c) (fun i => f ∘ h i))
        (entry (transport f c) (fun i => f ∘ h i)) (fun i => f ∘ t i) := by
  funext u
  rcases u with ⟨_|⟨i,a⟩,hu⟩|⟨⟨⟨⟨_|⟨k,a⟩,hu⟩,i⟩,he⟩,j⟩ <;>
    simp [Rack.coeff,origin,entry,traceIntercept,transport,map_sum]

def lifted (α β : J → Bar p) (b : Bar p) (c : I → B → Option J → Bar p) (h : I → J → Bar p) :=
  TracePerfect (f ∘ α) (f ∘ β) (f b) (transport f c) (fun i => f ∘ h i)

include H in
theorem layer_bound [Nontrivial I] (o : I) (hs : Cover s.val) (ho : Odd p)
    (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0)
    (hc : ∀ i a, Line α (c i a)) (hp : lifted (padicResidueLift p) α β b c h)
    (ι : ℂ_[p] ≃+* ℂ) :
    ‖Routing.layer (d:=d) (turn σ B) ι s (equations (β:=β) (d:=d) σ τ α b c h)‖ ≤
      (Rack.fan (J:=J) o (links hs)).bound *
      Real.sqrt ((p^d:ℕ):ℝ) ^ Fintype.card (Rack.Axis o ↥s.val J) := by
  let g := padicResidueLift p
  obtain ⟨t⟩ := points_ex σ τ o (NeZero.pos d) hβ hb
  have ht (j) : (∏ i, (g ∘ t.val i) j) = (g ∘ β) j := by
    simp only [Function.comp_apply,← map_prod,t.property.prod]
  have hz (j) : (g ∘ β) j ≠ 0 := (map_ne_zero g).mpr (hb j)
  rw [layer_eq hs]
  apply Rack.wave_bound o σ τ _ t hb _ _ (compatible σ s hs)
    ι ho (origin_fixed H s) (entry_fixed H s)
  · rw [lift_coeff]
    exact nonzero hs ht hp hz
  rw [lift_coeff]
  exact nondegenerate o hs ht hp (line_lift g hc) hz

def toll (o : I) (J : Type) [Fintype J] (s : Finset (Option (I × B))) : ℕ :=
  if hs : Cover s then (Rack.fan (J:=J) o (links hs)).bound else 0

def budgetSum {U : Type} [Fintype U] (ρ : Equiv.Perm U) (A : Parts ρ → ℕ) := ∑ s, A s

def allowance (o : I) (σ : Equiv.Perm I) (B J : Type) [Fintype B] [Fintype J] :=
  budgetSum (turn σ B) (fun s => 2 * toll o J s.val)

omit [NeZero d] in
theorem axis_count (o : I) (s : Finset (Option (I × B)))
    (hB : Fintype.card B + 1 = Fintype.card J) :
    Fintype.card (Rack.Axis o ↥s J) ≤
      2 * Fintype.card (Option (I × B)) + (Fintype.card I - Fintype.card J - 1) := by
  have ht := card_le_univ s
  have hi : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨o⟩
  rw [Fintype.card_option,Fintype.card_prod] at ht
  unfold Rack.Axis
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_prod,Fintype.card_option,
    Fintype.card_prod,core_card,← hB,Nat.sub_mul,one_mul,Nat.mul_add,mul_one]
  omega

omit [NeZero d] in
theorem axis_cost (o : I) (s : Finset (Option (I × B)))
    (hB : Fintype.card B + 1 = Fintype.card J) {q : ℕ} (hq : 0 < q) :
    Real.sqrt q ^ Fintype.card (Rack.Axis o ↥s J) ≤
      Real.sqrt q ^ (Fintype.card I - Fintype.card J - 1) *
      ((q ^ Fintype.card (Option (I × B)) : ℕ) : ℝ) := by
  have hr : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by exact_mod_cast hq)
  apply (pow_le_pow_right₀ hr (axis_count o s hB)).trans
  rw [pow_add,pow_mul,Real.sq_sqrt (by positivity),mul_comm,Nat.cast_pow]

variable [Nontrivial I] (o : I) (ho : Odd p)
    (hB : Fintype.card B + 1 = Fintype.card J)
    (hc : ∀ i a, Line α (c i a)) (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0)
    (hγ : invariant τ (p^d) γ) (hg : ∀ j, γ j ≠ 0)
    (hp : lifted (padicResidueLift p) α β b c h)
    (hp' : lifted (padicResidueLift p) α γ b c h)

include H ho hB hc hβ hb hγ hg hp hp' in
theorem layer_difference (s : Parts (turn σ B)) (ι : ℂ_[p] ≃+* ℂ) :
    ‖Routing.layer (d:=d) (turn σ B) ι s (equations (β:=β) (d:=d) σ τ α b c h) -
      Routing.layer (d:=d) (turn σ B) ι s (equations (β:=γ) (d:=d) σ τ α b c h)‖ ≤
      ((2 * toll o J s.val : ℕ) : ℝ) *
      (Real.sqrt ((p^d:ℕ):ℝ) ^ (Fintype.card I - Fintype.card J - 1) *
        (((p^d) ^ Fintype.card (Option (I × B)) : ℕ) : ℝ)) := by
  by_cases hs : Cover s.val
  · have he := layer_bound H o hs ho hβ hb hc hp ι
    have hf := layer_bound H o hs ho hγ hg hc hp' ι
    refine (norm_sub_le _ _).trans ((add_le_add he hf).trans ?_)
    rw [← two_mul,toll,dite_eq_left hs,Nat.cast_mul,Nat.cast_ofNat,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (axis_cost o s.val hB (pow_pos (Fact.out : p.Prime).pos _))
      (by positivity)
  rw [lost σ τ s hs hβ hb hγ hg ι,sub_self,norm_zero]
  positivity

theorem scale_gap {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]
    (ρ : Equiv.Perm U) (ι : ℂ_[p] ≃+* ℂ) (e : X → U → Bar p) (f : Y → U → Bar p)
    (he : ∀ x, invariant ρ (p^d) (e x)) (hf : ∀ y, invariant ρ (p^d) (f y))
    (A : Parts ρ → ℕ) (R : ℝ)
    (h : ∀ s, ‖Routing.layer (d:=d) ρ ι s e - Routing.layer (d:=d) ρ ι s f‖ ≤
      (A s : ℝ) * (R * (((p^d)^Fintype.card U : ℕ):ℝ))) :
    |((satisfy e).card:ℝ) - (satisfy f).card| ≤ (budgetSum ρ A : ℝ) * R := by
  have hd : 0 < (p^d) ^ Fintype.card U := pow_pos (pow_pos (Fact.out : p.Prime).pos _) _
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hd)
  have h₀ := (norm_sum_le (univ : Finset (Parts ρ))
    (fun s => Routing.layer (d:=d) ρ ι s e - Routing.layer (d:=d) ρ ι s f)).trans
    (sum_le_sum (fun s _ => h s))
  rw [sum_sub_distrib,layer_sum ρ ι e he,layer_sum ρ ι f hf,← sub_mul,norm_mul,
    ← sum_mul,← Nat.cast_sum,← mul_assoc] at h₀
  simp only [← Complex.ofReal_natCast,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)] at h₀
  exact h₀

include H ho hB hc hβ hb hγ hg hp hp' in
theorem satisfy_difference :
    |((satisfy (equations (β:=β) (d:=d) σ τ α b c h)).card:ℝ) -
      (satisfy (equations (β:=γ) (d:=d) σ τ α b c h)).card| ≤
    (allowance o σ B J:ℝ) *
      Real.sqrt ((p^d:ℕ):ℝ) ^ (Fintype.card I - Fintype.card J - 1) := by
  obtain ⟨ι⟩ := PhasePath.cp_equiv p
  unfold allowance
  refine scale_gap (d:=d) (turn σ B) ι (equations (β:=β) (d:=d) σ τ α b c h)
    (equations (β:=γ) (d:=d) σ τ α b c h) (equation_fixed H) (equation_fixed H)
    (fun s => 2 * toll o J s.val)
    (Real.sqrt ((p^d:ℕ):ℝ) ^ (Fintype.card I - Fintype.card J - 1)) ?_
  intro s
  have hh := layer_difference H o ho hB hc hβ hb hγ hg hp hp' s ι
  exact hh

def traced (σ : Equiv.Perm I) (d : ℕ) [NeZero d] (α β : J → Bar p) (b : Bar p) :=
  (words σ d α β).filter fun x => ∑ i, x.val i = b

omit [Nontrivial I] [Fintype B] [NeZero d] in
theorem eval_trace {t : I → J → Bar p} {u : I → Bar p}
    (hh : ∀ i, ∑ j, h i j = 1) (ht : ∀ i j, u i - α j = t i j) :
    traceIntercept α h b + ∑ i, ∑ j, h i j * t i j = (∑ i, u i) - b := by
  simp only [traceIntercept,← ht,mul_sub,sum_sub_distrib,← sum_mul,hh,
    one_mul,mul_comm (α _)]
  ring

omit [Nontrivial I] in
include H hB hc hp in
theorem traced_eq (r : J) :
    (traced σ d α β b).card =
      (satisfy (equations (β:=β) (d:=d) σ τ α b c h)).card := by
  have hh (i) : ∑ j, h i j = 1 := by
    apply (padicResidueLift p).injective
    rw [map_sum,map_one]
    exact hp.normal i
  have hg := (Perfect.back _ hp.simple).good
  apply card_bij (fun u hu => matrixOf σ τ u (mem_filter.mp hu).1 H.nodes)
  · intro u hu
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro (_|⟨i,a⟩)
    · exact (eval_trace (u:=u.val) (α:=α) (b:=b) hh (fun _ _ => rfl)).trans
        (sub_eq_zero.mpr (mem_filter.mp hu).2)
    exact affine_on (hc i) (u.val i) a
  · intro u hu v hv he
    apply Subtype.ext
    funext i
    exact sub_left_injective (show u.val i - α r = v.val i - α r from
      congrFun (congrFun (congrArg Subtype.val he) i) r)
  intro x hx
  have hz := (mem_filter.mp hx).2
  have he (i j) : x.val i j + α j = x.val i r + α r :=
    affine_unique (he:=hc i) (hg i) r hB (x:=x.val i) (fun a => hz (some (i,a))) j
  let u : V σ p d := ⟨fun i => x.val i r + α r, fun i => by
    change x.val (σ i) r + α r = (x.val i r + α r)^(p^d)
    rw [← he (σ i) (τ r),x.property.move,H.nodes,add_pow_char_pow]⟩
  have ht (i j) : u.val i - α j = x.val i j := sub_eq_of_eq_add (he i j).symm
  have hu : u ∈ words σ d α β := mem_filter.mpr ⟨mem_univ _,fun j => by
    simp only [ht,x.property.prod]⟩
  have hm := hz none
  rw [equations,eval_trace hh ht,sub_eq_zero] at hm
  exact ⟨u,mem_filter.mpr ⟨hu,hm⟩,Subtype.ext (funext fun i => funext (ht i))⟩

def Ready {L : Type} [Field L] (B : Type) [Fintype B] (f : Bar p →+* L)
    (σ : Equiv.Perm I) (τ : Equiv.Perm J) (d : ℕ) (α β γ : J → Bar p) (b : Bar p) :=
  ∃ (c : I → B → Option J → Bar p) (h : I → J → Bar p),
    (∀ i a, Line α (c i a)) ∧ follows σ τ (p^d) c ∧
    (∀ i j, h (σ i) (τ j) = h i j ^ (p^d)) ∧
    lifted f α β b c h ∧ lifted f α γ b c h

include ho hB hβ hb hγ hg in
theorem traced_difference (r : J) (ha : invariant τ (p^d) α) (ht : b ^ (p^d) = b)
    (hr : Ready B (padicResidueLift p) σ τ d α β γ b) :
    |((traced σ d α β b).card : ℝ) - (traced σ d α γ b).card| ≤
      (allowance o σ B J:ℝ) *
        Real.sqrt ((p^d:ℕ):ℝ) ^ (Fintype.card I - Fintype.card J - 1) := by
  obtain ⟨c,h,hc,hs,hh,hp,hp'⟩ := hr
  have H : Aligned σ τ d α b c h := ⟨ha,ht,hs,hh⟩
  rw [traced_eq H hB hc hp r,traced_eq H hB hc hp' r]
  exact satisfy_difference H o ho hB hc hβ hb hγ hg hp hp'

end Board

end
end GFGStep
end

/- RegularPairs -/
section
open Finset
open scoped Classical
namespace GFGStep
noncomputable section
open TgfqtShortProof Dwork TgfqtShortProof.Toric
open Table Descent Coord Module
namespace LiftTrace

variable {p : ℕ} [Fact p.Prime] {d : ℕ}
variable {I B J : Type} [Fintype I] [Fintype B] [Fintype J]
variable {α β γ : J → Bar p} {b : Bar p} {r : J}
variable {L : Type} [Field L] (f : Bar p →+* L)
variable (σ : Equiv.Perm I) (τ : Equiv.Perm J) (hr : τ r = r)

def general (r : J) (α : J → Bar p) (x : Slots I (Option B) r → Bar p)
    (i : I) (a : B) := form r α x i (some a)

def shift (r : J) (x : Slots I (Option B) r → Bar p) (i : I) (j : J) :=
  close r x i none j + if j = r then 1 else 0

omit [Fintype I] [Fintype B] in
theorem shift_sum (x : Slots I (Option B) r → Bar p) (i : I) :
    ∑ j, shift r x i j = 1 := by
  simp [shift,close,sum_sub_distrib,sum_add_distrib]

omit [Fintype I] [Fintype B] in
theorem shift_turn (x : Slots I (Option B) r → Bar p)
    (hx : invariant (slotPerm σ τ (Option B) hr) (p^d) x) (i : I) (j : J) :
    shift r x (σ i) (τ j) = shift r x i j ^ (p^d) := by
  have he : τ j = r ↔ j = r := (show τ j = r ↔ τ j = τ r by rw [hr]).trans τ.injective.eq_iff
  rw [shift,shift,close_turn σ τ hr x hx,he,add_pow_char_pow]
  split <;> simp [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

omit [Fintype I] [Fintype B] in
theorem free_values (x : Slots I (Option B) r → Bar p) (v : Bar p) :
    traceTests r (transport f (general r α x)) (fun i => f ∘ shift r x i)
      (f ∘ extend r β v) = fun i => i.elim (f v) (f ∘ x) := by
  funext u
  rcases u with _|⟨i,_|a,j⟩
  · simp [traceTests,extend]
  · simp [traceTests,shift,close,prepare,j.property]
  simp [traceTests,general,transport,free_slot]

include hr in
theorem ready (x : Slots I (Option B) r → Bar p) (v : Bar p) (hv : v ≠ 0)
    (ha : invariant τ (p^d) α) (hb : ∀ j, β j ≠ 0) (hg : ∀ j, γ j ≠ 0)
    (hx : invariant (slotPerm σ τ (Option B) hr) (p^d) x)
    (hno : ¬ Spoiled I B r (f ∘ α) (f ∘ β) (f ∘ γ) (f b) (fun i => i.elim (f v) (f ∘ x))) :
    Board.Ready B f σ τ d α (extend r β v) (extend r γ v) b := by
  have he (z : J → Bar p) (hz : ∀ j, z j ≠ 0) (h : z = β ∨ z = γ) :
      Board.lifted f α (extend r z v) b (general r α x) (shift r x) := by
    by_contra hn
    refine hno ⟨_,_,f ∘ extend r z v,free_values f x v,
      (fun i a => (form_line x i (some a)).map _),?_,
      (fun j => (map_ne_zero f).mpr (extend_ne hz hv j)),?_,hn⟩
    · intro i;simp only [Function.comp_apply,← map_sum,shift_sum,map_one]
    intro j hj
    rcases h with rfl|rfl <;> simp [extend,hj]
  exact ⟨_,_,(fun i a => form_line x i (some a)),
    (fun i a j => form_turn σ τ hr x hx ha i (some a) j),
    shift_turn σ τ hr x hx,he β hb (.inl rfl),he γ hg (.inr rfl)⟩

theorem grid_over (A B : Type) [Fintype A] [Fintype B] [Nonempty A]
    (hn : Fintype.card A < p * Fintype.card J)
    (r : J) (hm : 2 ≤ Fintype.card J) (he : Fintype.card B ≤ Fintype.card J - 1)
    (f : Bar p →+* L) : ∃ H : ℕ, ∀ a b g : J → Bar p, ∀ t : Bar p, Function.Injective a →
        ∀ D : Basis (Slots A (Option B) r) (Bar p) (Slots A (Option B) r → Bar p), ∀ V W : Finset (Bar p),
        H < V.card → H < W.card →
        ∃ (v : Bar p) (x : Slots A (Option B) r → Bar p), v ∈ V ∧ (∀ i, x i ∈ W) ∧
        ¬ Spoiled A B r (f ∘ a) (f ∘ b) (f ∘ g) (f t) (fun i => i.elim (f v) (f ∘ mix D x)) := by
  let _ : CharP L p := charP_of_injective_ringHom f.injective p
  obtain ⟨H,hH⟩ := uniform A B L hn r hm he
  refine ⟨H,fun a b g t ha D V W hv hw => ?_⟩
  let e : Bar p ↪ L := ⟨f,f.injective⟩
  let s : extraTests A B r → Finset L := fun i => i.elim (V.map e) (fun _ => W.map e)
  have hs (i) : H < (s i).card := by
    cases i <;> simp [s,hv,hw]
  obtain ⟨y,hy,hb⟩ := hH (f ∘ a) (f ∘ b) (f ∘ g) (f t) (f.injective.comp ha) _ (Descent.mix_onto f D) s hs
  obtain ⟨v,hv',he⟩ := mem_map.mp (show y none ∈ V.map e from hy none)
  have h (i) : ∃ z ∈ W, f z = y (some i) :=
    mem_map.mp (show y (some i) ∈ W.map e from hy (some i))
  choose x hx he' using h
  refine ⟨v,x,hv',hx,?_⟩
  have ht : (fun i : extraTests A B r => i.elim (f v) (f ∘ mix D x)) =
      sweep (fun j i => f (D j i)) y := by
    funext i
    rcases i with _|i
    · exact he
    change (f ∘ mix D x) i = mix (fun j i => f (D j i)) (y ∘ some) i
    rw [← mix_map f D x,show f ∘ x = y ∘ some from funext he']
  rw [ht]
  exact hb

def PoorBound (B : Type) [Fintype B] (f : Bar p →+* L) (σ : Equiv.Perm I)
    (r : J) (H : ℕ) : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (τ : Equiv.Perm J), τ r = r →
  ∀ (a b g : J → Bar p) (t : Bar p), Function.Injective a → invariant τ (p^d) a → (∀ j, b j ≠ 0) →
  (∀ j, g j ≠ 0) →
  ∀ V : Finset (Bar p), V.card ≤ p^d → (∀ v ∈ V, v ≠ 0) →
    (∀ v ∈ V, ¬ Board.Ready B f σ τ d a (extend r b v) (extend r g v) t) → V.card ≤ H

theorem uniform_exception [Nonempty I] (B : Type) [Fintype B] (r : J)
    (hn : Fintype.card I < p * Fintype.card J)
    (hm : 2 ≤ Fintype.card J) (he : Fintype.card B ≤ Fintype.card J - 1)
    (f : Bar p →+* L) :
    ∃ H : ℕ, ∀ σ : Equiv.Perm I, PoorBound B f σ r H := by
  obtain ⟨H,hH⟩ := grid_over I B hn r hm he f
  refine ⟨H,?_⟩
  intro σ d hd τ hr a b g t ha ht hb hg V hV hne hno
  by_contra! hv
  obtain ⟨D,hD⟩ := basis_exists (p:=p) (slotPerm σ τ (Option B) hr) hd
  let e : Ext p d 1 ↪ Bar p := ⟨Subtype.val,Subtype.val_injective⟩
  let W := univ.map e
  have hw : H < W.card := by
    unfold W
    rw [card_map,card_univ,card_fqSubfield _ _ _ hd le_rfl,mul_one]
    exact hv.trans_le hV
  obtain ⟨v,x,hmv,hx,hn⟩ := hH _ b g t ha D V W hv hw
  have he (i) : x i ^ (p^d) = x i := by
    obtain ⟨a,_,he⟩ := mem_map.mp (hx i)
    rw [← he]
    change a.val ^ (p^d) = a.val
    simpa only [mul_one] using (mem_fqSubfield_of_pos hd (le_refl 1)).mp a.property
  exact hno _ hmv (ready f σ τ hr _ v (hne _ hmv) ht hb hg (shift_fixed _ D hD x he) hn)

theorem few_all (B : Type) [Fintype B] {H : ℕ}
    (hH : ∀ σ : Equiv.Perm I, PoorBound B f σ r H)
    {W : Type} [Fintype W] (w : W → Bar p)
    (hw : Function.Injective w) (hW : Fintype.card W ≤ p^d)
    (hd : 1 ≤ d) (hr : τ r = r) (hi : Function.Injective α) (ha : invariant τ (p^d) α)
    (hb : ∀ j, β j ≠ 0) (hg : ∀ j, γ j ≠ 0) (b : Bar p) :
    ∃ T : Finset W, T.card ≤ Fintype.card (Equiv.Perm I) * H ∧
      ∀ v ∉ T, w v ≠ 0 → ∀ σ : Equiv.Perm I,
        Board.Ready B f σ τ d α (extend r β (w v)) (extend r γ (w v)) b := by
  let S (σ : Equiv.Perm I) := univ.filter fun v => w v ≠ 0 ∧
    ¬ Board.Ready B f σ τ d α (extend r β (w v)) (extend r γ (w v)) b
  have hs (σ) : (S σ).card ≤ H := by
    let e : W ↪ Bar p := ⟨w,hw⟩
    rw [← card_map (f:=e)]
    apply hH σ d hd τ hr α β γ b hi ha hb hg
    · rw [card_map];exact (card_le_univ _).trans hW
    · intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
      exact (mem_filter.mp hu).2.1
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
    exact (mem_filter.mp hu).2.2
  refine ⟨univ.biUnion S,?_,?_⟩
  · refine card_biUnion_le.trans ?_
    simpa using sum_le_sum (s:=univ) (fun σ _ => hs σ)
  intro v hv hw σ
  by_contra hn
  exact hv (mem_biUnion.mpr ⟨σ,mem_univ _,mem_filter.mpr ⟨mem_univ _,hw,hn⟩⟩)

end LiftTrace

end
end GFGStep
end

/- TraceProgressions -/
section
open Finset Polynomial
open scoped Classical
namespace GFGStep
noncomputable section
open GFG TgfqtShortProof Dwork TgfqtShortProof.Toric
open Table Descent Equiv
namespace Label

variable {K : Type} [Field K] [Fintype K]
variable {p : ℕ} [Fact p.Prime] {n d : ℕ} [Algebra K (Bar p)]
variable {f : K[X]} {x : Fin n → Bar p} {σ : Perm (Fin n)}

open ProductFiber FqtBezoutUnitsAndProgressionAvgAux
variable {a g : K[X]} {b : K}
variable {J : Type} {α : J → Bar p} (hc : Fintype.card K = p^d)

def classes (n : ℕ) (g a : K[X]) (b : K) :=
  (GFG.M K n).filter fun f => g ∣ f-a ∧ f.nextCoeff = b

def run (n : ℕ) (g a : K[X]) (b : K) : ℝ :=
  ∑ f ∈ classes n g a b, GFG.mu f

theorem mem_classes : f ∈ classes n g a b ↔
    IsMonicOfDegree f n ∧ g ∣ f-a ∧ f.nextCoeff = b := by
  rw [classes,mem_filter,mem_M]

omit [Fintype K] in
theorem oriented (he : f.map (algebraMap K (Bar p)) = factor x) (z : Bar p) :
    aeval z f = aeval z a ↔ ∏ i, (x i - z) = Count.valAt n a z := by
  rw [← eval_map_algebraMap,he,factor,eval_prod]
  have h : (∏ i, (x i - z)) = (-1:Bar p)^n * ∏ i, (z - x i) := by
    rw [show (-1:Bar p)^n = ∏ _i : Fin n, (-1:Bar p) by simp,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by ring
  rw [h,Count.valAt,mul_right_inj' (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]
  simp

variable (ha : ∀ j, α j ∈ splitRoots (Bar p) g)
    (he : ∀ z ∈ splitRoots (Bar p) g, ∃ j, α j = z)
    (hg : g.Monic) (hs : Squarefree g)

include ha he hg hs in
theorem progress (hx : f.map (algebraMap K (Bar p)) = factor x) :
    g ∣ f-a ↔ ∀ j, (∏ i, (x i - α j)) = Count.valAt n a (α j) := by
  constructor
  · intro hd j
    apply (oriented hx _).mp
    obtain ⟨u,hu⟩ := hd
    have h := congrArg (aeval (α j)) hu
    rw [map_sub,map_mul,(splitRoots_mem.mp (ha j)).2,zero_mul] at h
    exact sub_eq_zero.mp h
  intro hr
  apply AdjoinRoot.mk_eq_mk.mp
  refine mk_eq_by_roots (E:=Bar p) hg hs (IsAlgClosed.splits _) ?_
  intro z hz
  obtain ⟨j,rfl⟩ := he z hz
  exact (oriented hx _).mpr (hr j)

variable [NeZero d] [Fintype J]

include hc ha he hg hs in
theorem fixed_union (σ : Perm (Fin n)) (a : K[X]) (b : K) :
    Board.traced σ d α (fun j => Count.valAt n a (α j)) (-algebraMap K (Bar p) b) =
      (classes n g a b).biUnion (fixedLabels σ d p) := by
  ext x
  rw [Board.traced,mem_filter,Table.words,mem_filter,mem_biUnion]
  constructor
  · rintro ⟨⟨_,hx⟩,ht⟩
    obtain ⟨f,hf,hd,hu⟩ := descends hc x
    refine ⟨f,mem_classes.mpr ⟨⟨hd,hf⟩,(progress ha he hg hs hu).mpr hx,?_⟩,
      mem_filter.mpr ⟨mem_univ _,hu⟩⟩
    apply (algebraMap K (Bar p)).injective
    rw [coefficient hu,ht,neg_neg]
  rintro ⟨f,hf,hx⟩
  obtain ⟨_,hd,ht⟩ := mem_classes.mp hf
  have hu := (mem_filter.mp hx).2
  refine ⟨⟨mem_univ _,(progress ha he hg hs hu).mp hd⟩,?_⟩
  rw [← ht,coefficient hu,neg_neg]

include hc ha he hg hs in
theorem word_count (σ : Perm (Fin n)) (a : K[X]) (b : K) :
    (Board.traced σ d α (fun j => Count.valAt n a (α j)) (-algebraMap K (Bar p) b)).card =
      ∑ f ∈ classes n g a b, (fixedLabels σ d p f).card := by
  rw [fixed_union hc ha he hg hs,card_biUnion]
  intro f _ t _ hft
  apply disjoint_left.mpr
  intro x hx hy
  exact hft (Polynomial.map_injective _ (algebraMap K (Bar p)).injective
    ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))

def response (n d : ℕ) [NeZero d] (α β : J → Bar p) (b : Bar p) : ℝ :=
  ∑ σ : Perm (Fin n), parity σ * (Board.traced σ d α β b).card

include hc ha he hg hs in
theorem response_run (ho : ringChar K ≠ 2) (n : ℕ) (a : K[X]) (b : K) :
    response n d α (Count.valAt n a ∘ α) (-algebraMap K (Bar p) b) =
    (Fintype.card (Perm (Fin n)) : ℝ) * ((-1)^n * run n g a b) := by
  have he' (σ : Perm (Fin n)) :
      parity σ * (Board.traced σ d α (Count.valAt n a ∘ α) (-algebraMap K (Bar p) b)).card =
      ∑ f ∈ classes n g a b, parity σ * (fixedLabels σ d p f).card := by
    rw [← mul_sum,← Nat.cast_sum,← word_count hc ha he hg hs]
    rfl
  unfold response
  simp_rw [he']
  rw [sum_comm,run,mul_sum,mul_sum]
  refine sum_congr rfl fun f hf => ?_
  have h := (mem_classes.mp hf).1
  exact signed_labels hc ho h.monic h.natDegree_eq

def combined (n : ℕ) [NeZero n] (B J : Type) [Fintype B] [Fintype J] : ℝ :=
  ∑ σ : Perm (Fin n), (Board.allowance (0 : Fin n) σ B J : ℝ)

theorem response_difference [NeZero n] [Nontrivial (Fin n)]
    {B : Type} [Fintype B] {τ : Perm J} {β γ : J → Bar p} {t : Bar p}
    (ho : Odd p) (hB : Fintype.card B + 1 = Fintype.card J)
    (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0)
    (hγ : invariant τ (p^d) γ) (hg : ∀ j, γ j ≠ 0)
    (r : J) (ha : invariant τ (p^d) α) (ht : t ^ (p^d) = t)
    (hr : ∀ σ : Perm (Fin n), Board.Ready B (padicResidueLift p) σ τ d α β γ t) :
    |response n d α β t - response n d α γ t| ≤
    combined n B J * Real.sqrt ((p^d:ℕ):ℝ) ^ (n - Fintype.card J - 1) := by
  rw [response,response,← sum_sub_distrib,combined,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro σ _
  rw [← mul_sub,abs_mul,abs_parity,one_mul]
  have h := Board.traced_difference (0:Fin n) ho hB hβ hb hγ hg r ha ht (hr σ)
  rwa [Fintype.card_fin] at h

include hc ha he hg hs in
theorem regular [NeZero n] [Nontrivial (Fin n)]
    {B : Type} [Fintype B] {τ : Perm J} {a' : K[X]}
    (ho : Odd p) (hoK : ringChar K ≠ 2) (hB : Fintype.card B + 1 = Fintype.card J)
    (r : J) (ht : invariant τ (p^d) α)
    (hu : IsCoprime a g) (hv : IsCoprime a' g)
    (hr : ∀ σ : Perm (Fin n), Board.Ready B (padicResidueLift p) σ τ d α
      (Count.valAt n a ∘ α) (Count.valAt n a' ∘ α) (-algebraMap K (Bar p) b)) :
    |run n g a b - run n g a' b| ≤ combined n B J *
      Real.sqrt (Fintype.card K) ^ (n - Fintype.card J - 1) := by
  let z := -algebraMap K (Bar p) b
  have hz : z ^ (p^d) = z := by
    rw [← hc]
    change (-algebraMap K (Bar p) b)^Fintype.card K = _
    rw [← map_neg,← map_pow,FiniteField.pow_card,map_neg]
  have h := response_difference ho hB
    (Count.values_turn hc ht n a) (fun j => Count.val_ne n hu (ha j))
    (Count.values_turn hc ht n a') (fun j => Count.val_ne n hv (ha j)) r ht hz hr
  rw [response_run hc ha he hg hs hoK,response_run hc ha he hg hs hoK,
    ← mul_sub,← mul_sub,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    Nat.abs_cast] at h
  rw [hc]
  have h1 : (1:ℝ) ≤ Fintype.card (Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
  exact (le_mul_of_one_le_left (abs_nonneg _) h1).trans h

variable {m H : ℕ} {u : K} {a' : K[X]}
open LiftTrace

include hc hg hs in
theorem slices [NeZero n] [Nontrivial (Fin n)]
    (hH : ∀ σ : Perm (Fin n), PoorBound (Fin m) (padicResidueLift p)
      σ (none : Option (Fin m)) H)
    (ho : Odd p) (hoK : ringChar K ≠ 2) (hm : g.natDegree = m)
    (hu : g.eval u ≠ 0) (h₁ : IsCoprime a g) (h₂ : IsCoprime a' g) (b : K) :
    ∃ T : Finset K, T.card ≤ n.factorial * H + 1 ∧ ∀ v ∉ T,
      |run n (extendG g u) (extendA g a u v) b -
        run n (extendG g u) (extendA g a' u v) b| ≤
      combined n (Fin m) (Option (Fin m)) * Real.sqrt (Fintype.card K) ^ (n - m - 2) := by
  obtain ⟨z,hi,h₀,hz,he⟩ := Count.labels (p:=p) hu hg hs hm
  obtain ⟨τ,ht⟩ := Count.roots_turn hc hz he hi
  have hβ (x : K[X]) (hx : IsCoprime x g) (j : Option (Fin m)) :
      (Count.valAt n (extendA g x u 1) ∘ z) j ≠ 0 :=
    Count.val_ne n (extendA_unit hx hu one_ne_zero) (hz j)
  obtain ⟨T,hT,hgood⟩ := few_all (padicResidueLift p) τ (Fin m) hH
    (Count.newValue (K:=K) p n) (Count.newValue_inj p n) hc.le (NeZero.pos d)
    (Count.fixes_extra hi h₀ hc ht) hi ht (hβ _ h₁) (hβ _ h₂) (-algebraMap K (Bar p) b)
  rw [@Fintype.card_perm (Fin n) (fun a b => Classical.propDecidable (a = b)) _,Fintype.card_fin] at hT
  refine ⟨insert 0 T,(card_insert_le _ _).trans (Nat.add_le_add_right hT 1),?_⟩
  intro v hv
  rw [mem_insert,not_or] at hv
  have hn : Count.newValue p n v ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    ((map_ne_zero (algebraMap K (Bar p))).mpr hv.1)
  have hr (σ : Perm (Fin n)) := hgood v hv.2 hn σ
  have hb := regular (n:=n) (B:=Fin m) (b:=b) hc hz he (extendG_monic hg u)
    (extendG_square hs hu) ho hoK (by simp) none ht (extendA_unit h₁ hu hv.1)
    (extendA_unit h₂ hu hv.1) (by
      intro σ
      rw [Count.changed hu hi h₀ hz hg n a v,Count.changed hu hi h₀ hz hg n a' v]
      exact hr σ)
  rw [Fintype.card_option,Fintype.card_fin,show n-(m+1)-1=n-m-2 by omega] at hb
  exact hb

def sliceBound (p n m H : ℕ) (C : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [CharP K p]
    (g a a' : K[X]) (u b : K), g.Monic → g.natDegree = m → Squarefree g →
    IsCoprime a g → IsCoprime a' g → g.eval u ≠ 0 →
    ∃ T : Finset K, T.card ≤ H ∧ ∀ v ∉ T,
      |run n (extendG g u) (extendA g a u v) b -
        run n (extendG g u) (extendA g a' u v) b| ≤
      C * Real.sqrt (Fintype.card K) ^ (n-m-2)

theorem uniform_slices (ho : Odd p) (hn : 2 ≤ n) (hm : 1 ≤ m) (ht : n < p * (m+1)) :
    ∃ (H : ℕ) (C : ℝ), 0 ≤ C ∧ sliceBound p n m H C := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin];exact hn)
  obtain ⟨H,hH⟩ := uniform_exception (I:=Fin n) (Fin m) (none : Option (Fin m))
    (p:=p) (by simp only [Fintype.card_option,Fintype.card_fin];exact ht)
    (by simp only [Fintype.card_option,Fintype.card_fin];omega) (by simp)
    (padicResidueLift p)
  refine ⟨n.factorial * H + 1,combined n (Fin m) (Option (Fin m)),
    by unfold combined;positivity,?_⟩
  intro F _ _ _ G A A' u b hG hM hS hA hA' hU
  obtain ⟨e,_,he⟩ := FiniteField.card F p
  let f := FiniteField.ringEquivOfCardEq (K:=F) (K':=Toric.Ext p e 1)
    (he.trans (std_card _ e.pos).symm)
  let _ : Algebra F (Bar p) := ((FqSubfield p e 1).subtype.comp f.toRingHom).toAlgebra
  have hoK : ringChar F ≠ 2 := by
    rw [ringChar.eq F p];intro h;rw [h] at ho;norm_num at ho
  exact slices he hG hS hH ho hoK hM hU hA hA' b

end Label

end
end GFGStep
end

/- ClassInduction -/
section
open Finset Polynomial
open scoped Classical
namespace GFGStep
noncomputable section
open GFG TgfqtShortProof.ProductFiber UniqueFactorizationMonoid
namespace Label

variable {K : Type} [Field K] [Fintype K]
variable {p m n d : ℕ} {f g a z c : K[X]} {b u : K}

omit [Fintype K] in
theorem inverse_class (ha : IsCoprime a g) (hz : IsCoprime g z) :
    ∃ c, IsCoprime c g ∧ ∀ f, g ∣ z * f - a ↔ g ∣ f - c := by
  obtain ⟨u,v,he⟩ := hz.symm
  have hj : g ∣ z * (u*a) - a := by
    refine ⟨-v*a,?_⟩
    linear_combination a * he
  have hu : IsCoprime u g := ⟨z,v,by rw [mul_comm z u];exact he⟩
  refine ⟨u*a,hu.mul_left ha,fun f => ?_⟩
  constructor
  · intro h
    apply hz.dvd_of_dvd_mul_left
    rw [mul_sub]
    simpa using dvd_sub h hj
  intro h
  have he' := dvd_add (dvd_mul_of_dvd_right h z) hj
  rwa [mul_sub,sub_add_sub_cancel] at he'

theorem prime_step (ho : ringChar K ≠ 2) (hz : z.Monic) (hi : Irreducible z)
    (hf : f.Monic) :
    GFG.mu (z*f) = (if z ∣ f then GFG.mu f else 0) - GFG.mu f := by
  by_cases hd : z ∣ f
  · have hs : ¬Squarefree (z*f) := fun h =>
      hi.not_isUnit ((squarefree_mul_iff.mp h).1 dvd_rfl hd)
    rw [GFG.mu,ite_eq_right hs,ite_eq_left hd,sub_self]
  have h : GFG.mu z = -1 := by
    rw [GFG.mu,ite_eq_left hi.squarefree,normalizedFactors_irreducible hi]
    simp
  rw [GFG.mu_mul ho hz hf (hi.coprime_iff_not_dvd.mpr hd),h,ite_eq_right hd]
  ring

theorem split_at (hu : g.eval u ≠ 0) (n : ℕ) (a : K[X]) (b : K) :
    run n g a b = ∑ v, run n (extendG g u) (extendA g a u v) b := by
  unfold run
  rw [← sum_fiberwise (classes n g a b) (fun f => f.eval u)]
  refine sum_congr rfl fun v _ => sum_congr ?_ fun _ _ => rfl
  ext f
  rw [mem_filter,mem_classes,mem_classes,extend_dvd hu]
  tauto

theorem prepend (hz : z.Monic)
    (he : ∀ f, g ∣ z * f - a ↔ g ∣ f - c) :
    z * f ∈ classes (z.natDegree+n) g a b ↔ f ∈ classes n g c (b-z.nextCoeff) := by
  rw [mem_classes,mem_classes,he]
  constructor
  · rintro ⟨⟨hd,hm⟩,hu,ht⟩
    have hf := hz.of_mul_monic_left hm
    rw [natDegree_mul hz.ne_zero hf.ne_zero] at hd
    rw [hz.nextCoeff_mul hf] at ht
    exact ⟨⟨Nat.add_left_cancel hd,hf⟩,hu,eq_sub_of_add_eq' ht⟩
  rintro ⟨⟨hd,hm⟩,hu,ht⟩
  exact ⟨⟨by rw [natDegree_mul hz.ne_zero hm.ne_zero,hd],hz.mul hm⟩,hu,
    by rw [hz.nextCoeff_mul hm,ht,add_sub_cancel]⟩

theorem mul_fiber (hz : z.Monic) (he : ∀ f, g ∣ z * f - a ↔ g ∣ f - c)
    (n : ℕ) (b : K) (W : K[X] → ℝ) :
    (∑ f ∈ classes (z.natDegree+n) g a b with z ∣ f, W f) =
      ∑ f ∈ classes n g c (b-z.nextCoeff), W (z*f) := by
  symm
  apply sum_bij (fun f _ => z*f)
  · intro f hf;exact mem_filter.mpr ⟨(prepend hz he).mpr hf,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => mul_left_cancel₀ hz.ne_zero h
  · intro f hf
    obtain ⟨h,⟨t,rfl⟩⟩ := mem_filter.mp hf
    exact ⟨t,(prepend hz he).mp h,rfl⟩
  exact fun _ _ => rfl

def zeroClass (n : ℕ) (g a : K[X]) (u b : K) :=
  run n (extendG g u) (extendA g a u 0) b

theorem zero_eq (hu : g.eval u ≠ 0) (n : ℕ) (a : K[X]) (b : K) :
    zeroClass n g a u b =
      ∑ f ∈ classes n g a b with (X - C u) ∣ f, GFG.mu f := by
  unfold zeroClass run
  refine sum_congr ?_ fun _ _ => rfl
  ext f
  rw [mem_filter,mem_classes,mem_classes,extend_dvd hu,dvd_iff_isRoot,IsRoot]
  tauto

theorem zero_step (ho : ringChar K ≠ 2) (hu : g.eval u ≠ 0)
    (he : ∀ f, g ∣ (X-C u) * f - a ↔ g ∣ f - c) (n : ℕ) (b : K) :
    zeroClass (n+1) g a u b = zeroClass n g c u (b+u) - run n g c (b+u) := by
  have h := mul_fiber (monic_X_sub_C u) he n b GFG.mu
  rw [natDegree_X_sub_C,add_comm 1,nextCoeff_X_sub_C,sub_neg_eq_add] at h
  rw [zero_eq hu,h,zero_eq hu,run,sum_filter,← sum_sub_distrib]
  exact sum_congr rfl fun f hf =>
    prime_step ho (monic_X_sub_C u) (irreducible_X_sub_C u) (mem_classes.mp hf).1.monic

theorem run_bound (n : ℕ) (g a : K[X]) (b : K) :
    |run n g a b| ≤ (classes n g a b).card := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_card_nsmul (classes n g a b) (fun f => |GFG.mu f|) 1
    (fun f _ => GFG.mu_abs f)

theorem run_trivial (n : ℕ) (g a : K[X]) (b : K) :
    |run n g a b| ≤ (Fintype.card K : ℝ)^n := by
  apply (run_bound _ _ _ _).trans
  have he := card_le_card (filter_subset (s:=GFG.M K n)
    (fun f => g ∣ f-a ∧ f.nextCoeff=b))
  rw [card_M] at he
  exact_mod_cast he

theorem run_last (hn : 0 < n) (hm : n ≤ g.natDegree + 1)
    (a : K[X]) (b : K) : |run n g a b| ≤ 1 := by
  refine (run_bound _ _ _ _).trans ?_
  suffices (classes n g a b).card ≤ 1 by exact_mod_cast this
  apply card_le_one.mpr
  intro f hf c hc
  obtain ⟨hf,hu,hx⟩ := mem_classes.mp hf
  obtain ⟨hc,hv,hy⟩ := mem_classes.mp hc
  by_contra he
  have ht : g ∣ f-c := by simpa using dvd_sub hu hv
  have h1 := natDegree_le_of_dvd ht (sub_ne_zero.mpr he)
  have h2 := hf.natDegree_sub_lt hn.ne' hc
  have hz := hx.trans hy.symm
  simp only [Polynomial.nextCoeff,hf.natDegree_eq,hc.natDegree_eq,ite_eq_right hn.ne'] at hz
  have hw : (f-c).coeff (n-1) = 0 := by rw [coeff_sub,hz,sub_self]
  rw [show n-1=(f-c).natDegree by omega,coeff_natDegree] at hw
  exact leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr he) hw

def Pair (p n m : ℕ) (A : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [CharP K p] (g a a' : K[X]) (b : K),
    g.Monic → g.natDegree = m → Squarefree g → IsCoprime a g → IsCoprime a' g →
    |run n g a b - run n g a' b| ≤ A * Real.sqrt (Fintype.card K) ^ (n-m)

def ZeroPair (p n m : ℕ) (A : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [CharP K p] (g a a' : K[X]) (b u : K),
    g.Monic → g.natDegree = m → Squarefree g → IsCoprime a g → IsCoprime a' g → g.eval u ≠ 0 →
    |zeroClass n g a u b - zeroClass n g a' u b| ≤ A * Real.sqrt (Fintype.card K) ^ (n-m-1)

theorem sqrt_ge_one (K : Type) [Field K] [Fintype K] :
    (1:ℝ) ≤ Real.sqrt (Fintype.card K) :=
  Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α:=K))

theorem last_case (p : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (hd : n ≤ m+1) :
    Pair p n m 2 ∧ ZeroPair p n m 2 := by
  have hw {F : Type} [Field F] [Fintype F] {G : F[X]} (A B : F[X]) (b : F)
      (h : n ≤ G.natDegree+1) (k : ℕ) :
      |run n G A b - run n G B b| ≤ 2 * Real.sqrt (Fintype.card F) ^ k := by
    refine (abs_sub _ _).trans ((add_le_add (run_last (by omega) h A b)
      (run_last (by omega) h B b)).trans ?_)
    rw [one_add_one_eq_two]
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (sqrt_ge_one _) (n:=k))
  constructor
  · intro F _ _ _ G A B b _ h _ _ _
    exact hw _ _ _ (by omega) _
  intro F _ _ _ G A B b u hg h _ _ _ _
  exact hw _ _ _ (by rw [extendG_degree hg];omega) _

variable {A B C₀ : ℝ} {H : ℕ}

theorem zero_pair (ho : Odd p) (hn : m ≤ n)
    (hA : 0 ≤ A) (h₁ : Pair p n m A) (h₂ : ZeroPair p n m A) :
    ZeroPair p (n+1) m (2*A) := by
  intro F _ _ _ G a a' b u hg hdeg hs ha ha' hu
  obtain ⟨c,hc,ec⟩ := inverse_class ha (linear_unit hu)
  obtain ⟨c',hc',ec'⟩ := inverse_class ha' (linear_unit hu)
  have hoK : ringChar F ≠ 2 := by rw [ringChar.eq F p];intro h;rw [h] at ho;norm_num at ho
  rw [zero_step hoK hu ec,zero_step hoK hu ec',sub_sub_sub_comm,
    show n+1-m-1=n-m by omega]
  have hz := h₂ F G c c' (b+u) u hg hdeg hs hc hc' hu
  have h := h₁ F G c c' (b+u) hg hdeg hs hc hc'
  refine (abs_sub _ _).trans ((add_le_add hz h).trans ?_)
  rw [two_mul,add_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (sqrt_ge_one F) (by omega)) hA) _

theorem next_pair (hn : n = m + (d + 2))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C₀)
    (h₁ : Pair p n (m+1) A) (h₂ : ZeroPair p n m B) (h₃ : sliceBound p n m H C₀) :
    Pair p n m (2*(m:ℝ)^n + ((H:ℝ)*(A+B+1)+C₀)) := by
  intro F _ _ _ G a a' b hg hdeg hs ha ha'
  have hpos : 0 ≤ (H:ℝ)*(A+B+1)+C₀ := by positivity
  rw [show n-m=d+2 by omega]
  by_cases hq : G.natDegree < Fintype.card F
  · obtain ⟨u,hu⟩ := fresh hg hq
    obtain ⟨T,hT,ht⟩ := h₃ F G a a' u b hg hdeg hs ha ha' hu
    rw [split_at hu n a,split_at hu n a',← sum_sub_distrib]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity : 0 ≤ 2*(m:ℝ)^n)) (by positivity))
    apply scale_split (add_nonneg hA hB) hC hT
    · intro v _
      by_cases hv : v = 0
      · subst v
        have h := h₂ F G a a' b u hg hdeg hs ha ha' hu
        rw [show n-m-1=d+1 by omega] at h
        exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      have h := h₁ F _ _ _ b (extendG_monic hg u) ((extendG_degree hg _).trans (by omega))
        (extendG_square hs hu) (extendA_unit ha hu hv) (extendA_unit ha' hu hv)
      rw [show n-(m+1)=d+1 by omega] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    intro v hv
    have h := ht v hv
    rwa [show n-m-2=d by omega] at h
  have hc : (Fintype.card F:ℝ) ≤ m := by exact_mod_cast (show Fintype.card F ≤ m by omega)
  refine (abs_sub _ _).trans ((add_le_add (run_trivial _ _ _ _)
    (run_trivial _ _ _ _)).trans ?_)
  rw [← two_mul]
  exact ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hc n)
    (by norm_num : (0:ℝ) ≤ 2)).trans (le_add_of_nonneg_right hpos)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (sqrt_ge_one _) (n:=d+2)))

theorem all_pairs [Fact p.Prime] (ho : Odd p) (d : ℕ) (hm : 1 ≤ m)
    (hd : m + d = n) (ht : n < p*(m+1)) :
    ∃ A : ℝ, 0 ≤ A ∧ Pair p n m A ∧ ZeroPair p n m A := by
  induction d generalizing n m with
  | zero =>
    obtain ⟨h₁,h₂⟩ := last_case p hm (n:=n) (by omega) (by omega)
    exact ⟨2,by norm_num,h₁,h₂⟩
  | succ d ih =>
    cases d with
    | zero =>
      obtain ⟨h₁,h₂⟩ := last_case p hm (n:=n) (by omega) (by omega)
      exact ⟨2,by norm_num,h₁,h₂⟩
    | succ d =>
      obtain ⟨A,hA,h₁,_⟩ := ih (n:=n) (m:=m+1) (by omega) (by omega) (by
        rw [Nat.mul_add p (m+1) 1];omega)
      obtain ⟨B,hB,h₂,h₃⟩ := ih (n:=n-1) (m:=m) hm (by omega) (by omega)
      have hz := zero_pair ho (by omega) hB h₂ h₃
      rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at hz
      obtain ⟨H,T,hT,hs⟩ := uniform_slices ho (by omega) hm ht
      have hr := next_pair (d:=d) (by omega) hA (by positivity) hT h₁ hz hs
      let R := 2*(m:ℝ)^n + ((H:ℝ)*(A+2*B+1)+T)
      have hp : 0 ≤ R := by unfold R;positivity
      refine ⟨R+2*B,by positivity,?_,?_⟩
      · intro F _ _ _ G a a' b h₁ h₂ h₃ h₄ h₅
        exact (hr F G a a' b h₁ h₂ h₃ h₄ h₅).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by positivity)) (by positivity))
      intro F _ _ _ G a a' b u h₁ h₂ h₃ h₄ h₅ h₆
      exact (hz F G a a' b u h₁ h₂ h₃ h₄ h₅ h₆).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hp) (by positivity))

end Label

end
end GFGStep
end

/- Fiber -/
section
open Polynomial

namespace GFG

variable {F : Type} [Field F]
variable {N B Q u A V c z x y : F[X]} {b k l : ℕ}

theorem residue (hB : IsCoprime B Q) (hQ : IsMonicOfDegree Q k) (N : F[X]) :
    ∃! u : F[X], u.degree < ↑k ∧ Q ∣ N - B * u := by
  obtain ⟨x, y, hxy⟩ := hB
  let r := x * N %ₘ Q
  have hr : r.degree < ↑k := by
    have h := degree_modByMonic_lt (x * N) hQ.monic
    rwa [degree_eq_natDegree hQ.ne_zero, hQ.natDegree_eq] at h
  have hv : Q ∣ N - B * r := by
    refine ⟨y * N + B * (x * N /ₘ Q), ?_⟩
    have hxn : r + Q * (x * N /ₘ Q) = x * N := modByMonic_add_div _ _
    calc
      _ = (x * B + y * Q) * N - B * r := by rw [hxy, one_mul]
      _ = Q * (y * N) + B * (x * N - r) := by ring
      _ = _ := by
        rw [show x * N - r = Q * (x * N /ₘ Q) by
          rw [sub_eq_iff_eq_add, add_comm]; exact hxn.symm]
        ring
  refine ⟨r, ⟨hr, hv⟩, ?_⟩
  intro v h
  have hd : Q ∣ B * (v - r) := by
    rw [show B * (v - r) = (N - B * r) - (N - B * v) by ring]
    exact dvd_sub hv h.2
  have hd' : Q ∣ v - r := IsCoprime.dvd_of_dvd_mul_left (IsCoprime.symm ⟨x,y,hxy⟩) hd
  have hlt : (v-r).degree < ↑k := (degree_sub_le _ _).trans_lt (max_lt h.1 hr)
  by_contra hne
  have hl := natDegree_le_of_dvd hd' (sub_ne_zero.mpr hne)
  rw [hQ.natDegree_eq] at hl
  exact hl.not_gt ((natDegree_lt_iff_degree_lt (sub_ne_zero.mpr hne)).mpr hlt)

noncomputable def nextCoeff (A B : F[X]) (b l : ℕ) : F :=
  (A - B * X ^ (l + 1)).coeff (b + l) - 1

theorem nextCoeff_iff (ha : IsMonicOfDegree A (b + l + 1)) (hb : IsMonicOfDegree B b)
    (hv : IsMonicOfDegree V (l + 1)) :
    IsMonicOfDegree (A - B * V) (b + l) ↔ V.coeff l = nextCoeff A B b l := by
  let t := V - X ^ (l + 1)
  have htl : t.natDegree ≤ l :=
    Nat.le_of_lt_succ (hv.natDegree_sub_X_pow (by omega))
  have htc : t.coeff l = V.coeff l := by simp [t, coeff_X_pow]
  have hdeg : (A - B * V).natDegree ≤ b + l := by
    have h := hb.mul hv
    rw [← Nat.add_assoc] at h
    exact Nat.le_of_lt_succ (ha.natDegree_sub_lt (by omega) h)
  have hB := ((isMonicOfDegree_iff B b).mp hb).2
  rw [isMonicOfDegree_iff, and_iff_right hdeg]
  rw [show A - B * V = A - B * X ^ (l + 1) - B * t by unfold t; ring,
    coeff_sub, coeff_mul_add_eq_of_natDegree_le hb.natDegree_eq.le htl, hB, one_mul, htc]
  unfold nextCoeff
  rw [sub_eq_iff_eq_add, eq_sub_iff_add_eq, add_comm 1 (V.coeff l), eq_comm]

noncomputable def centerV (A B : F[X]) (b l : ℕ) : F[X] :=
  X ^ (l + 1) + monomial l (nextCoeff A B b l)

theorem centerV_spec (ha : IsMonicOfDegree A (b + l + 1)) (hb : IsMonicOfDegree B b) :
    IsMonicOfDegree (centerV A B b l) (l + 1) ∧
    IsMonicOfDegree (A - B * centerV A B b l) (b + l) := by
  have hv : IsMonicOfDegree (centerV A B b l) (l + 1) :=
    (isMonicOfDegree_X_pow F _).add_right ((natDegree_monomial_le _).trans_lt (Nat.lt_succ_self l))
  exact ⟨hv, (nextCoeff_iff ha hb hv).mpr (by simp [centerV, coeff_X_pow])⟩

theorem center_exists (hN : IsMonicOfDegree N (k + (b + l + 1)))
    (hb : IsMonicOfDegree B b) (hq : IsMonicOfDegree Q k) (hcop : IsCoprime B Q) :
    ∃ c z : F[X], IsMonicOfDegree c (k + (l+1)) ∧ IsMonicOfDegree z (b+l) ∧
      B * c + Q * z = N := by
  obtain ⟨u, ⟨hu, hd⟩, _⟩ := residue hcop hq N
  have hlu : u.natDegree ≤ k := natDegree_le_iff_degree_le.mpr hu.le
  have hbu : (B * u).natDegree < k + (b + l + 1) :=
    (natDegree_mul_le_of_le hb.natDegree_eq.le hlu).trans_lt (by omega)
  obtain ⟨A, hA, h⟩ := hN.of_dvd_sub (by omega) hq hbu hd
  rw [Nat.add_sub_cancel_left] at hA
  obtain ⟨hv, hz⟩ := centerV_spec hA hb
  refine ⟨u + Q * centerV A B b l, A - B * centerV A B b l,
    IsMonicOfDegree.add_left (by omega) (hq.mul hv), hz, ?_⟩
  rw [h]
  ring

theorem center_bij (hc : IsMonicOfDegree c (k + (l+1))) (hz : IsMonicOfDegree z (b+l))
    (he : B * c + Q * z = N) (hb : IsMonicOfDegree B b) (hq : IsMonicOfDegree Q k)
    (hcop : IsCoprime B Q) :
    Set.BijOn (fun w : F[X] => (c + Q * w, z - B * w)) {w | w.degree < ↑l}
      {p | IsMonicOfDegree p.1 (k + (l+1)) ∧ IsMonicOfDegree p.2 (b+l) ∧
        B * p.1 + Q * p.2 = N} := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    change w.degree < ↑l at hw
    change IsMonicOfDegree (c + Q * w) _ ∧ IsMonicOfDegree (z - B * w) _ ∧ _
    refine ⟨hc.add_right (by
      have hwl : w.natDegree ≤ l := natDegree_le_iff_degree_le.mpr hw.le
      exact (natDegree_mul_le_of_le hq.natDegree_eq.le hwl).trans_lt (by omega)), ?_, ?_⟩
    · by_cases h : w = 0
      · simpa [h] using hz
      · have hw' := (natDegree_lt_iff_degree_lt h).mpr hw
        exact hz.sub (natDegree_mul_le.trans_lt (by rw [hb.natDegree_eq]; omega))
    · change B * (c + Q * w) + Q * (z - B * w) = N
      rw [← he]
      ring
  · intro w _ w' _ h
    exact mul_left_cancel₀ hq.ne_zero (add_left_cancel (congrArg Prod.fst h))
  · rintro ⟨c', z'⟩ ⟨_, hz', he'⟩
    change IsMonicOfDegree z' (b+l) at hz'
    change B * c' + Q * z' = N at he'
    have hd : B * (c' - c) = Q * (z - z') := by
      linear_combination he' - he
    obtain ⟨w, hw⟩ := hcop.symm.dvd_of_dvd_mul_left (show Q ∣ B * (c' - c) from ⟨_, hd⟩)
    have hwz : B * w = z - z' := by
      rw [hw, mul_left_comm B Q] at hd
      exact mul_left_cancel₀ hq.ne_zero hd
    have hsmall : w.degree < ↑l := by
      by_cases h : w = 0
      · simp [h]
      · have hne := mul_ne_zero hb.ne_zero h
        have hpos : b + l ≠ 0 := by
          intro hbl
          rw [hbl, isMonicOfDegree_zero_iff] at hz hz'
          exact hne (by rw [hwz, hz, hz', sub_self])
        have hlt := hz.natDegree_sub_lt hpos hz'
        rw [← hwz, natDegree_mul hb.ne_zero h, hb.natDegree_eq] at hlt
        exact (natDegree_lt_iff_degree_lt h).mp (by omega)
    refine ⟨w, hsmall, Prod.ext ?_ ?_⟩
    · change c + Q * w = c'
      rw [← hw, add_sub_cancel]
    · change z - B * w = z'
      rw [hwz, sub_sub_cancel]

def Good (N B Q : F[X]) : Prop := IsCoprime B Q ∧ IsCoprime B N ∧ IsCoprime Q N

theorem cop_other (h : x + y = N) (hx : IsCoprime x N) : IsCoprime y N := by
  obtain ⟨u,v,he⟩ := hx
  refine ⟨-u, u+v, ?_⟩
  calc
    _ = u * (N-y) + v * N := by ring
    _ = 1 := by rw [show N-y = x by rw [← h, add_sub_cancel_right], he]

theorem cop_pair (h : x + y = N) (hx : IsCoprime x N) : IsCoprime x y := by
  obtain ⟨u,v,he⟩ := hx
  refine ⟨u+v,v,?_⟩
  rw [← h] at he
  calc
    _ = u * x + v * (x+y) := by ring
    _ = 1 := he

theorem good_of_eq (he : B * c + Q * z = N) (hqz : IsCoprime (Q * z) N) :
    Good N B Q ∧ IsCoprime c N ∧ IsCoprime c z := by
  have hbc := cop_other ((add_comm _ _).trans he) hqz
  have hpair := cop_pair he hbc
  exact ⟨⟨hpair.of_mul_left_left.of_mul_right_left, hbc.of_mul_left_left,
    hqz.of_mul_left_left⟩, hbc.of_mul_left_right, hpair.of_mul_left_right.of_mul_right_right⟩

theorem good_form (hg : Good N B Q) (he : B * c + Q * z = N) :
    IsCoprime Q c ∧ IsCoprime (-B) z ∧ IsCoprime Q (-B) ∧
    IsCoprime (Q * -B) N ∧ Q * z - (-B) * c = N := by
  obtain ⟨hbq,hb,hq⟩ := hg
  have hqc : IsCoprime Q c := by
    rw [← he] at hq
    exact hq.of_add_mul_left_right.of_mul_right_right
  have hbz : IsCoprime B z := by
    rw [← he] at hb
    exact hb.of_mul_add_left_right.of_mul_right_right
  refine ⟨hqc,hbz.neg_left,hbq.symm.neg_right,hq.mul_left hb.neg_left,?_⟩
  rw [neg_mul, sub_neg_eq_add, add_comm, he]

theorem cop_iff (hg : Good N B Q) (he : B * c + Q * z = N) :
    IsCoprime (Q * z) N ↔ IsCoprime c N := by
  refine ⟨fun h => (good_of_eq he h).2.1, ?_⟩
  intro h
  exact cop_other he (hg.2.1.mul_left h)

theorem affine_eq (he : B * c + Q * z = N) (w : F[X]) :
    B * (c + Q * w) + Q * (z - B * w) = N := by
  rw [← he]
  ring

open Finset
open scoped Classical

variable [Fintype F]

theorem fiber_sum {R : Type} [AddCommMonoid R]
    (hc : IsMonicOfDegree c (k + (l+1))) (hz : IsMonicOfDegree z (b+l))
    (he : B * c + Q * z = N) (hb : IsMonicOfDegree B b) (hq : IsMonicOfDegree Q k)
    (hg : Good N B Q) (g : F[X] → F[X] → R) :
    (∑ c' ∈ M F (k + (l+1)), ∑ z' ∈ M F (b+l),
      if B * c' + Q * z' = N ∧ IsCoprime (Q * z') N then g c' z' else 0) =
    ∑ w ∈ box F l, if IsCoprime (c + Q * w) N then g (c + Q * w) (z - B * w) else 0 := by
  let P := fun p : F[X] × F[X] => B * p.1 + Q * p.2 = N
  let S := ((M F (k + (l+1))) ×ˢ (M F (b+l))).filter P
  let W := fun a : F[X] => (c + Q * a, z - B * a)
  let f := fun p : F[X] × F[X] => if IsCoprime (Q * p.2) N then g p.1 p.2 else 0
  have hbij : Set.BijOn W ↑(box F l) ↑S := by
    have hm : (↑S : Set (F[X] × F[X])) =
        {p | IsMonicOfDegree p.1 (k + (l+1)) ∧ IsMonicOfDegree p.2 (b+l) ∧
          B * p.1 + Q * p.2 = N} := by
      ext p
      simp only [S, P, mem_coe, mem_filter, mem_product, mem_M, Set.mem_ofPred_eq, and_assoc]
    have hw : (↑(box F l) : Set F[X]) = {w | w.degree < ↑l} := by ext w; simp only [mem_coe, mem_box, Set.mem_ofPred_eq]
    rw [hm, hw]
    exact center_bij hc hz he hb hq hg.1
  have him : (box F l).image W = S := by
    apply Finset.coe_injective
    rw [coe_image, hbij.image_eq]
  calc
    _ = ∑ p ∈ S, f p := by
      unfold S
      rw [sum_filter, sum_product]
      simp only [f, ite_and]
    _ = ∑ w ∈ box F l, f (W w) := by rw [← him, sum_image hbij.injOn]
    _ = _ := by
      apply sum_congr rfl
      intro w _
      simp only [W, f, cop_iff hg (affine_eq he w)]

theorem bad_fiber {R : Type} [AddCommMonoid R] (j m : ℕ)
    (hg : ¬ Good N B Q) (g : F[X] → F[X] → R) :
    (∑ c' ∈ M F j, ∑ z' ∈ M F m,
      if B * c' + Q * z' = N ∧ IsCoprime (Q * z') N then g c' z' else 0) = 0 := by
  apply sum_eq_zero
  intro a _
  apply sum_eq_zero
  intro z' _
  exact ite_eq_right fun h => hg (good_of_eq h.1 h.2).1

end GFG
end

/- Switch -/
section
open Polynomial Finset
open scoped Classical

namespace GFG

theorem split_degrees (g : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n+1), g i) = (∑ i ∈ range (n/2+1), g i) +
      ∑ k ∈ range ((n+1)/2), g (n-k) := by
  have h := sum_Ico_reflect g 0 (show (n+1)/2 ≤ n+1 by omega)
  rw [Nat.Ico_zero_eq_range, Nat.sub_zero, show n+1-(n+1)/2 = n/2+1 by omega] at h
  rw [h, sum_range_add_sum_Ico _ (by omega)]

variable {F : Type} [Field F] [Fintype F]
variable {n j k : ℕ} {N : F[X]}

theorem factor_sum (hj : j ≤ n) (hc : IsMonicOfDegree (R := F) N j)
    (u : F[X] → ℝ) :
    (∑ f ∈ M F n with N ∣ f, u f) = ∑ z ∈ M F (n-j), u (N*z) := by
  symm
  apply sum_bij (fun z _ => N*z)
  · intro z hz
    exact mem_filter.mpr ⟨mem_M.mpr (by
      have h := hc.mul (mem_M.mp hz)
      rwa [Nat.add_sub_of_le hj] at h), dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => mul_left_cancel₀ hc.ne_zero h
  · intro f hf
    obtain ⟨hf, z,rfl⟩ := mem_filter.mp hf
    refine ⟨z,mem_M.mpr (hc.of_mul_left ?_),rfl⟩
    rw [Nat.add_sub_of_le hj]
    exact mem_M.mp hf
  · exact fun _ _ => rfl

def sideRange (n : ℕ) (second : Bool) : Finset ℕ :=
  if second then range ((n+1)/2) else range (n/2+1)

def sideDegree (n k : ℕ) (second : Bool) : ℕ := if second then n-k else k

noncomputable def sideMu (second : Bool) (Q z : F[X]) : ℝ :=
  if second then mu z else mu Q

theorem mem_side {second : Bool} :
    k ∈ sideRange n second ↔ (if second then 2*k < n else 2*k ≤ n) := by
  cases second <;> simp [sideRange] <;> omega

theorem side_le {second : Bool} (h : k ∈ sideRange n second) :
    2 * k ≤ n ∧ sideDegree n k second ≤ n := by
  rw [mem_side] at h
  cases second <;> simp [sideDegree] at * <;> omega

noncomputable def pairWeight (n k : ℕ) (second : Bool) (P : F[X] → Prop) [DecidablePred P] : ℝ :=
  ∑ Q ∈ M F k, ∑ z ∈ M F (n-k), if P (Q*z) then sideMu second Q z else 0

theorem sum_switch (n : ℕ) (P : F[X] → Prop) [DecidablePred P] :
    (∑ f ∈ M F n with P f, L f) =
      -((∑ k ∈ sideRange n false, (sideDegree n k false : ℝ) * pairWeight n k false P) +
        (∑ k ∈ sideRange n true, (sideDegree n k true : ℝ) * pairWeight n k true P)) := by
  let a := fun (j : ℕ) (f : F[X]) => (j:ℝ) * ∑ c ∈ M F j with c ∣ f, mu c
  let g := fun j => ∑ f ∈ M F n with P f, a j f
  have h (j : ℕ) (hj : j ≤ n) : g j = (j:ℝ) * pairWeight n j false P := by
    unfold g a
    rw [← mul_sum]
    congr 1
    simp_rw [sum_filter (s := M F j)]
    rw [sum_comm]
    unfold pairWeight
    apply sum_congr rfl
    intro c hc
    rw [sum_filter]
    have ht : (∑ f ∈ M F n, if P f then if c ∣ f then mu c else 0 else 0) =
        ∑ f ∈ M F n with c ∣ f, if P f then mu c else 0 := by
      rw [sum_filter]
      exact sum_congr rfl fun f _ => by split_ifs <;> rfl
    rw [ht, factor_sum hj (mem_M.mp hc)]
    rfl
  have main : (∑ f ∈ M F n with P f, L f) = -(∑ j ∈ range (n+1), g j) := by
    unfold g
    rw [sum_comm, ← sum_neg_distrib]
    exact sum_congr rfl fun f hf => L_degree_sum (mem_M.mp (mem_filter.mp hf).1)
  rw [main, split_degrees]
  congr 1
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro k hk
    exact h k (by rw [mem_range] at hk; omega)
  · apply sum_congr rfl
    intro k hk
    rw [h _ (Nat.sub_le _ _)]
    change (↑(n-k) : ℝ) * _ = (↑(n-k) : ℝ) * _
    congr 1
    unfold pairWeight
    rw [Nat.sub_sub_self (by rw [mem_range] at hk; omega : k ≤ n), sum_comm]
    apply sum_congr rfl
    intro Q _
    apply sum_congr rfl
    intro z _
    rw [mul_comm z Q]
    rfl

noncomputable def progression (n : ℕ) (N c : F[X]) : ℝ :=
  ∑ f ∈ M F n with c ∣ N-f, L f

noncomputable def selected (n : ℕ) (N c : F[X]) : ℝ :=
  ∑ f ∈ M F n with IsCoprime f N ∧ c ∣ N-f, L f

noncomputable def piece (n : ℕ) (N : F[X]) (j : ℕ) : ℝ :=
  ∑ c ∈ M F j with IsCoprime c N, mu c * selected n N c

noncomputable def short (n : ℕ) (N : F[X]) : ℝ :=
  -(∑ j ∈ range (cut n+1), (j:ℝ) * piece n N j)

noncomputable def longPart (n : ℕ) (N : F[X]) : ℝ :=
  -(∑ j ∈ Icc (cut n+1) (n+1), (j:ℝ) * piece n N j)

noncomputable def original (n : ℕ) (N : F[X]) : ℝ :=
  ∑ f ∈ M F n, L f * L (N-f)

noncomputable def restricted (n : ℕ) (N : F[X]) : ℝ :=
  ∑ f ∈ M F n with IsCoprime f N, L f * L (N-f)

omit [Fintype F] in
theorem forced_coprime {f c : F[X]} (hf : IsCoprime f N) (hd : c ∣ N-f) :
    IsCoprime c N := by
  have h := cop_other (show f + (N-f) = N by ring) hf
  exact h.of_isCoprime_of_dvd_left hd

theorem all_moduli (n j : ℕ) (N : F[X]) :
    piece n N j = ∑ c ∈ M F j, mu c * selected n N c := by
  unfold piece
  apply sum_filter_of_ne
  intro c _ h
  by_contra hnc
  apply h
  unfold selected
  exact mul_eq_zero_of_right _ (sum_eq_zero fun f hf => False.elim
    (hnc (forced_coprime (mem_filter.mp hf).2.1 (mem_filter.mp hf).2.2)))

theorem piece_comm (n j : ℕ) (N : F[X]) :
    piece n N j = ∑ f ∈ M F n with IsCoprime f N, L f * ∑ c ∈ M F j with c ∣ N-f, mu c := by
  rw [all_moduli]
  unfold selected
  simp_rw [sum_filter (s := M F j), mul_sum]
  rw [sum_comm (s := (M F n).filter (fun f => IsCoprime f N))]
  apply sum_congr rfl
  intro c _
  simp only [sum_filter, mul_ite, mul_zero, ite_and, mul_comm (mu c)]

theorem restricted_eq (hN : IsMonicOfDegree N (n+1)) :
    restricted n N = short n N + longPart n N := by
  have he : (Icc (cut n+1) (n+1)) = Ico (cut n+1) (n+1+1) := by
    ext i
    simp only [mem_Ico, mem_Icc]
    omega
  unfold restricted short longPart
  rw [he, ← neg_add, sum_range_add_sum_Ico _ (by unfold cut; omega)]
  simp_rw [piece_comm, mul_sum]
  rw [sum_comm (s := range (n+1+1)), ← sum_neg_distrib]
  apply sum_congr rfl
  intro f hf
  have hm := mem_M.mp (mem_filter.mp hf).1
  have h := hN.sub (show f.natDegree < n+1 by rw [hm.natDegree_eq]; omega)
  rw [L_degree_sum h, mul_neg, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [← mul_sum]
  ring

theorem drop_error (hN : IsMonicOfDegree N (n+1)) (c : F[X]) :
    |selected n N c - progression n N c| ≤ (n:ℝ)+1 := by
  let t := (M F n).filter (fun f => c ∣ N-f)
  have e : selected n N c = ∑ f ∈ t with IsCoprime f N, L f := by
    unfold selected t
    rw [filter_filter]
    simp only [and_comm]
  rw [e, show progression n N c = ∑ f ∈ t, L f by rfl,
    ← sum_filter_add_sum_filter_not t (fun f => IsCoprime f N) L,
    sub_add_cancel_left, abs_neg, abs_of_nonneg (sum_nonneg fun f _ => L_nonneg _)]
  refine le_trans ?_ (show (∑ f ∈ M F n with ¬ IsCoprime f N, L f) ≤ (n:ℝ)+1 by
    simpa only [hN.natDegree_eq,Nat.cast_succ] using bad_weight hN.monic n)
  apply sum_le_sum_of_subset_of_nonneg _ (fun f _ _ => L_nonneg f)
  exact filter_subset_filter _ (filter_subset _ _)

end GFG
end

/- Points -/
section
open Polynomial Finset
open scoped Classical

namespace GFG

variable {F : Type} [Field F] {p f : F[X]} {n k : ℕ}

noncomputable def points (F : Type) [Field F] (n : ℕ) : Finset (AlgebraicClosure F) :=
  ((X ^ (Nat.card F ^ n) - X : F[X]).rootSet (AlgebraicClosure F)).toFinset

noncomputable def characteristic (n : ℕ) (x : AlgebraicClosure F) : F[X] :=
  let p := minpoly F x
  p ^ (n / p.natDegree)

theorem minpoly_fiber (hp : p.Monic) (hi : Irreducible p) (x : AlgebraicClosure F) :
    x ∈ (p.rootSet (AlgebraicClosure F)).toFinset ↔ minpoly F x = p := by
  rw [Set.mem_toFinset,mem_rootSet,and_iff_right hi.ne_zero]
  exact ⟨fun hr => (minpoly.eq_of_irreducible_of_monic hi hr hp).symm,
    fun he => he ▸ minpoly.aeval F x⟩

variable [Fintype F] {x : AlgebraicClosure F}

theorem points_sep (F : Type) [Field F] [Fintype F] (hn : 0 < n) :
    (X ^ (Nat.card F ^ n) - X : F[X]).Separable := by
  unfold Separable
  rw [derivative_sub,derivative_X_pow,derivative_X,Nat.card_eq_fintype_card,
    Nat.cast_pow,Nat.cast_card_eq_zero,zero_pow hn.ne',map_zero,zero_mul,zero_sub]
  exact isCoprime_one_right.neg_right

theorem points_card (F : Type) [Field F] [Fintype F] (hn : 0 < n) :
    (points F n).card = Fintype.card F ^ n := by
  rw [points,Set.toFinset_card,card_rootSet_eq_natDegree (points_sep F hn) (IsAlgClosed.splits _),
    Nat.card_eq_fintype_card]
  exact natDegree_X_pow_sub_X (one_lt_pow₀ Fintype.one_lt_card hn.ne')

theorem mem_points (hn : 0 < n) : x ∈ points F n ↔ (minpoly F x).natDegree ∣ n := by
  have hp := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := F) x)
  have h1 : 1 < Nat.card F := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  rw [points,Set.mem_toFinset,mem_rootSet,
    and_iff_right (X_pow_sub_X_ne_zero (one_lt_pow₀ h1 hn.ne')),
    hp.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X,minpoly.dvd_iff]

theorem char_power (hn : 0 < n) (hx : x ∈ points F n) :
    (minpoly F x).Monic ∧ Irreducible (minpoly F x) ∧ 0 < n / (minpoly F x).natDegree := by
  have hi : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  exact ⟨minpoly.monic hi,minpoly.irreducible hi,
    Nat.div_pos (Nat.le_of_dvd hn ((mem_points hn).mp hx)) (minpoly.natDegree_pos hi)⟩

theorem char_mem (hn : 0 < n) (hx : x ∈ points F n) : characteristic n x ∈ M F n := by
  obtain ⟨hm,_,_⟩ := char_power hn hx
  apply mem_M.mpr
  dsimp only [characteristic]
  exact ⟨(natDegree_pow ..).trans (Nat.div_mul_cancel ((mem_points hn).mp hx)),hm.pow _⟩

theorem point_fiber (hp : p.Monic) (hi : Irreducible p) (hk : 0 < k)
    (hd : (p^k).natDegree = n) :
    (points F n).filter (fun x => characteristic n x = p^k) =
      (p.rootSet (AlgebraicClosure F)).toFinset := by
  rw [natDegree_pow] at hd
  have hn : 0 < n := hd ▸ Nat.mul_pos hk hi.natDegree_pos
  ext x
  rw [mem_filter,minpoly_fiber hp hi]
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨hm,hj,ha⟩ := char_power hn hx
    exact power_unique hm hj ha hp hi h
  · intro he
    rw [mem_points hn,he,← hd]
    refine ⟨dvd_mul_left ..,?_⟩
    dsimp only [characteristic]
    rw [he,Nat.mul_div_cancel _ hi.natDegree_pos]

theorem weight_card (hn : 0 < n) (hd : f.natDegree = n) :
    L f = (((points F n).filter fun x => characteristic n x = f).card:ℝ) := by
  rcases L_cases f with h | ⟨p,k,hp,hi,hk,rfl,h⟩
  · have he : (points F n).filter (fun x => characteristic n x = f) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      obtain ⟨hm,hi,hk⟩ := char_power hn hx
      rw [← he] at h
      have hx' : L (characteristic n x) = ((minpoly F x).natDegree : ℝ) := L_power hm hi hk
      have hl := hi.natDegree_pos
      exact (ne_of_gt (by exact_mod_cast hl : (0:ℝ) < (minpoly F x).natDegree))
        (hx'.symm.trans h)
    rw [h,he,card_empty,Nat.cast_zero]
  · rw [h,point_fiber hp hi hk hd,Set.toFinset_card,card_rootSet_eq_natDegree
      (PerfectField.separable_iff_squarefree.mpr hi.squarefree) (IsAlgClosed.splits _)]

theorem weight_sum (hn : 0 < n) (W : F[X] → ℝ) :
    ∑ f ∈ M F n, L f * W f = ∑ x ∈ points F n, W (characteristic n x) := by
  rw [← sum_fiberwise_of_maps_to (s := points F n) (t := M F n)
    (g := characteristic n) (fun _ hx => char_mem hn hx)]
  apply sum_congr rfl
  intro f hf
  rw [weight_card hn (mem_M.mp hf).natDegree_eq,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]

theorem weight_total (F : Type) [Field F] [Fintype F] (hn : 0 < n) :
    ∑ f ∈ M F n, L f = q F ^ n := by
  simpa only [mul_one, sum_const,nsmul_eq_mul,points_card F hn, q, Nat.cast_pow] using
    weight_sum hn (fun _ : F[X] => 1)

end GFG
end

/- NormForm -/
section
open Polynomial Finset
open scoped Classical

namespace GFG

variable {F : Type} [Field F] [Fintype F] {x : AlgebraicClosure F} {n : ℕ}

theorem frob_period (x : AlgebraicClosure F) (hn : 0 < n) :
    x ^ (Fintype.card F ^ n) = x ↔ (minpoly F x).natDegree ∣ n := by
  rw [← mem_points hn,points,Set.mem_toFinset,mem_rootSet,Nat.card_eq_fintype_card,
    and_iff_right (X_pow_sub_X_ne_zero (one_lt_pow₀ Fintype.one_lt_card hn.ne')),
    map_sub,map_pow,aeval_X,sub_eq_zero]

theorem orbit_distinct (x : AlgebraicClosure F) :
    Function.Injective (fun i : Fin (minpoly F x).natDegree => x ^ (Fintype.card F ^ i.val)) := by
  let d := (minpoly F x).natDegree
  have hlt {i j : ℕ} (hj : j < d) (hij : i < j)
      (h : x ^ (Fintype.card F ^ i) = x ^ (Fintype.card F ^ j)) : False := by
    let σ := FiniteField.frobeniusAlgHom F (AlgebraicClosure F)
    have hh : x ^ (Fintype.card F ^ (j-i)) = x := by
      apply (σ ^ i).injective
      change (σ ^ i) (x ^ (Fintype.card F ^ (j-i))) = (σ ^ i) x
      unfold σ
      rw [frob_iterate,frob_iterate,← pow_mul,← pow_add,Nat.sub_add_cancel hij.le,h]
    have hd : d ≤ j-i := Nat.le_of_dvd (by omega) ((frob_period x (by omega)).mp hh)
    omega
  intro i j h
  exact Fin.ext <| Nat.le_antisymm (le_of_not_gt fun h' => hlt i.isLt h' h.symm)
    (le_of_not_gt fun h' => hlt j.isLt h' h)

noncomputable def normPoly (n : ℕ) (x : AlgebraicClosure F) : (AlgebraicClosure F)[X] :=
  ∏ i ∈ range n, (X-C (x^(Fintype.card F ^ i)))

theorem orbit_product (x : AlgebraicClosure F) :
    (minpoly F x).map (algebraMap F (AlgebraicClosure F)) =
      normPoly (minpoly F x).natDegree x := by
  unfold normPoly
  rw [← Fin.prod_univ_eq_prod_range]
  refine product_linear ((minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _)
    (natDegree_map _) _ (orbit_distinct x) ?_
  intro i
  rw [IsRoot,eval_map_algebraMap,← frob_iterate,aeval_algHom_apply,minpoly.aeval,map_zero]

theorem normPoly_multiple (x : AlgebraicClosure F) (k : ℕ) :
    normPoly (k * (minpoly F x).natDegree) x = (normPoly (minpoly F x).natDegree x)^k := by
  let d := (minpoly F x).natDegree
  have hm : 0 < d := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)
  have hd : x^(Fintype.card F ^ d) = x := (frob_period x hm).mpr dvd_rfl
  change normPoly (k*d) x = normPoly d x ^ k
  induction k with
  | zero => simp [normPoly]
  | succ k ih =>
    rw [Nat.succ_mul,add_comm,pow_succ',← ih]
    unfold normPoly
    rw [prod_range_add]
    simp_rw [pow_add, pow_mul, hd]

theorem char_map (hn : 0 < n) (hx : x ∈ points F n) :
    (characteristic n x).map (algebraMap F (AlgebraicClosure F)) = normPoly n x := by
  dsimp only [characteristic]
  rw [Polynomial.map_pow,orbit_product, ← normPoly_multiple,Nat.div_mul_cancel ((mem_points hn).mp hx)]

noncomputable def extend (g : F[X]) := g.map (algebraMap F (AlgebraicClosure F))

end GFG
end

/- Layer -/
section
open Polynomial Finset
open scoped Classical

namespace GFG
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n d k : ℕ}

def layer (F : Type) [Field F] [Fintype F] (n : ℕ) :
    IntermediateField F (AlgebraicClosure F) :=
  let σ := FiniteField.frobeniusAlgHom F (AlgebraicClosure F) ^ max 1 n
  (σ.equalizer (AlgHom.id _ _)).toIntermediateField (by
    intro x hx
    change σ x = x at hx
    change σ x⁻¹ = x⁻¹
    rw [map_inv₀, hx])

theorem mem_layer (hn : 0 < n) (x : AlgebraicClosure F) :
    x ∈ layer F n ↔ x ∈ points F n := by
  change (FiniteField.frobeniusAlgHom F (AlgebraicClosure F) ^ max 1 n) x = x ↔ _
  rw [max_eq_right hn,frob_iterate,frob_period x hn,mem_points hn]

theorem layer_points (n : ℕ) (x : AlgebraicClosure F) :
    x ∈ points F (max 1 n) ↔ x ∈ layer F n := by
  rw [← mem_layer (by omega)]
  change (FiniteField.frobeniusAlgHom F (AlgebraicClosure F) ^ max 1 (max 1 n)) x = x ↔
    (FiniteField.frobeniusAlgHom F (AlgebraicClosure F) ^ max 1 n) x = x
  rw [max_eq_right (le_max_left 1 n)]

instance layerFintype (F : Type) [Field F] [Fintype F] (n : ℕ) : Fintype (layer F n) :=
  Fintype.ofFinset (points F (max 1 n)) (layer_points n)

theorem weight_layer (hn : 0 < n) (W : F[X] → ℂ) :
    ∑ f ∈ M F n, (L f : ℂ) * W f =
      ∑ x : layer F n, W (characteristic n (x : AlgebraicClosure F)) := by
  have he : (∑ x ∈ points F n, W (characteristic n x)) =
      ∑ x : layer F n, W (characteristic n (x : AlgebraicClosure F)) := by
    symm
    refine sum_bij' (fun x _ => x.1) (fun x hx => ⟨x, (mem_layer hn x).mpr hx⟩) ?_ ?_ ?_ ?_ ?_
    · exact fun x _ => (mem_layer hn x.1).mp x.2
    · exact fun _ _ => mem_univ _
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  rw [← he,← sum_fiberwise_of_maps_to (s := points F n) (t := M F n)
    (g := characteristic n) (fun _ hx => char_mem hn hx)]
  apply sum_congr rfl
  intro f hf
  rw [weight_card hn (mem_M.mp hf).natDegree_eq, Complex.ofReal_natCast,
    ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]

end
end GFG
end

/- Series -/
section
noncomputable section
open Polynomial Finset Filter Topology
open scoped Classical
namespace GFGSeries
variable {K : Type} [Field K] [Fintype K] {P A : K[X]} {s t : Finset K[X]}
def q (K : Type) [Fintype K] : ℝ := Fintype.card K
lemma qp (K : Type) [Field K] [Fintype K] : 0 < q K := by unfold q; positivity

def mon (K : Type) [Field K] [Fintype K] (n : ℕ) : Finset K[X] :=
  univ.image fun f : Fin n → K => (X : K[X]) ^ n + ((degreeLTEquiv K n).symm f).val

omit [Fintype K] in
lemma madd (ha : A.Monic) (n : ℕ) (hn : A.natDegree = n) (b : K[X]) :
    (A + b).Monic ∧ (A + b).natDegree = n ↔ b.degree < A.degree := by
  constructor
  · rintro ⟨hm, hd⟩
    have e : (A+b).degree = A.degree := by
      rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree ha.ne_zero, hd, hn]
    have h := degree_sub_lt_left e hm.ne_zero (hm.trans ha.symm)
    rwa [e, add_sub_cancel_left] at h
  · intro h
    have m := ha.add_of_left h
    have e := degree_add_eq_left_of_degree_lt h
    rw [degree_eq_natDegree m.ne_zero, degree_eq_natDegree ha.ne_zero, hn] at e
    exact ⟨m, by simpa using e⟩

@[simp] lemma mem_mon {n : ℕ} : A ∈ mon K n ↔ A.Monic ∧ A.natDegree = n := by
  unfold mon
  rw [mem_image]
  constructor
  · rintro ⟨f, -, rfl⟩
    apply (madd (monic_X_pow n) n (natDegree_X_pow n) _).mpr
    rw [degree_X_pow]
    exact mem_degreeLT.mp (Subtype.property _)
  · intro h
    have b := (madd (monic_X_pow n) n (natDegree_X_pow n) (A - X^n)).mp (by simpa)
    rw [degree_X_pow] at b
    exact ⟨degreeLTEquiv K n ⟨_, mem_degreeLT.mpr b⟩, mem_univ _, by simp⟩

lemma moncard (K : Type) [Field K] [Fintype K] (n : ℕ) : ((mon K n).card : ℝ) = q K ^ n := by
  unfold mon
  rw [card_image_of_injective]
  · simp [q]
  · intro x y h
    exact (degreeLTEquiv K n).symm.injective (Subtype.ext (add_left_cancel h))

def Good (P : K[X]) := P.Monic ∧ Irreducible P
def Valid (s : Finset K[X]) := ∀ P ∈ s, Good P
def prodP (s : Finset K[X]) := ∏ P ∈ s, P
omit [Fintype K] in
lemma Valid.sub (hs : Valid s) (ht : t ⊆ s) : Valid t := fun _ h => hs _ (ht h)
omit [Fintype K] in
lemma Good.pos (hp : Good P) : 0 < P.natDegree := by
  by_contra! e
  exact hp.2.not_isUnit (hp.1.isUnit_iff.mpr (hp.1.natDegree_eq_zero.mp (by omega)))
omit [Fintype K] in
lemma Good.eq (hp : Good P) (ha : Good A) (h : P ∣ A) : P = A :=
  eq_of_monic_of_associated hp.1 ha.1 ((hp.2.dvd_irreducible_iff_associated ha.2).mp h)
omit [Fintype K] in
lemma Valid.mon (hs : Valid s) : (prodP s).Monic :=
  monic_prod_of_monic _ _ fun i hi => (hs i hi).1
omit [Fintype K] in
lemma Valid.deg (hs : Valid s) : (prodP s).natDegree = ∑ P ∈ s, P.natDegree :=
  natDegree_prod_of_monic _ _ fun i hi => (hs i hi).1
omit [Fintype K] in
lemma Valid.dvd (hs : Valid s) : prodP s ∣ A ↔ ∀ P ∈ s, P ∣ A := by
  refine ⟨fun h p hp => dvd_trans (dvd_prod_of_mem (fun x => x) hp) h, fun h => prod_dvd_of_coprime ?_ h⟩
  intro p hp r hr hne
  exact (hs p hp).2.coprime_iff_not_dvd.mpr fun he => hne ((hs p hp).eq (hs r hr) he)
omit [Fintype K] in
lemma Valid.mem (hs : Valid s) (hp : Good P) : P ∣ prodP s ↔ P ∈ s := by
  constructor
  · intro hd
    by_contra hn
    have hc : IsCoprime P (prodP s) := IsCoprime.prod_right_iff.mpr fun i hi =>
      hp.2.coprime_iff_not_dvd.mpr fun h => hn ((hp.eq (hs i hi) h).symm ▸ hi)
    exact hp.2.coprime_iff_not_dvd.mp hc hd
  · exact fun h => dvd_prod_of_mem (fun x => x) h
omit [Fintype K] in
lemma Valid.sq (hs : Valid s) : Squarefree (prodP s) := by
  induction s using Finset.induction_on with
  | empty => simp [prodP]
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self ..)
    have hv := hs.sub (subset_insert p s)
    rw [show prodP (insert p s) = p * prodP s by simp [prodP, hn], squarefree_mul_iff]
    exact ⟨(hp.2.coprime_iff_not_dvd.mpr (mt (hv.mem hp).mp hn)).isRelPrime, hp.2.squarefree, ih hv⟩

omit [Fintype K] in
lemma represent (ha : A.Monic) (hsq : Squarefree A) : ∃ s, Valid s ∧ prodP s = A := by
  induction A using WellFounded.induction (measure (fun f : K[X] => f.natDegree)).wf with
  | h a ih =>
    by_cases hu : IsUnit a
    · exact ⟨∅, by simp [Valid], by simp [prodP, ha.eq_one_of_isUnit hu]⟩
    obtain ⟨p, hm, hir, b, rfl⟩ := exists_monic_irreducible_factor a hu
    have hp : Good p := ⟨hm, hir⟩
    have hb := hm.of_mul_monic_left ha
    obtain ⟨hc, -, hsqb⟩ := squarefree_mul_iff.mp hsq
    obtain ⟨s, hv, rfl⟩ := ih b (by change b.natDegree < (p*b).natDegree; rw [hm.natDegree_mul hb]; exact Nat.lt_add_of_pos_left hp.pos) hb hsqb
    have hn : p ∉ s := fun h => hir.not_isUnit (hc (dvd_refl _) ((hv.mem hp).mpr h))
    exact ⟨insert p s, by simpa [Valid, hp] using (show Good p ∧ Valid s from ⟨hp,hv⟩), by simp [prodP, hn]⟩

def avg (K : Type) [Field K] [Fintype K] (n : ℕ) (f : K[X] → ℝ) := (∑ a ∈ mon K n, f a) / q K ^ n
lemma avg_dvd (ha : A.Monic) (n : ℕ) (f : K[X] → ℝ) :
    avg K n (fun b => if A ∣ b then f b else 0) =
    if A.natDegree ≤ n then avg K (n-A.natDegree) (fun b => f (A*b)) / q K ^ A.natDegree else 0 := by
  unfold avg
  rw [← sum_filter]
  split_ifs with h
  · have e : (mon K n).filter (A ∣ ·) = (mon K (n-A.natDegree)).image (A * ·) := by
      ext b
      simp only [mem_filter, mem_mon, mem_image]
      constructor
      · rintro ⟨⟨hb, hd⟩, c, rfl⟩
        have hc := ha.of_mul_monic_left hb
        rw [ha.natDegree_mul hc] at hd
        exact ⟨c, ⟨hc, by omega⟩, rfl⟩
      · rintro ⟨c, ⟨hc, he⟩, rfl⟩
        exact ⟨⟨ha.mul hc, by rw [ha.natDegree_mul hc, he]; omega⟩, dvd_mul_right ..⟩
    rw [e, sum_image (mul_right_injective₀ ha.ne_zero).injOn, div_div, ← pow_add, Nat.sub_add_cancel h]
  · have e : (mon K n).filter (A ∣ ·) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun b hb => ?_
      obtain ⟨hb', hd⟩ := mem_filter.mp hb
      obtain ⟨hm, he⟩ := mem_mon.mp hb'
      exact h (he ▸ natDegree_le_of_dvd hd hm.ne_zero)
    simp [e]
end GFGSeries
end

noncomputable section
open Polynomial Finset Filter Topology
open scoped Classical
namespace GFGSeries
variable {K : Type} [Field K] [Fintype K] {P A : K[X]} {s t : Finset K[X]}
def wt (s : Finset K[X]) (w : K[X] → ℝ) (a : K[X]) := ∏ P ∈ s, if P ∣ a then w P else 1
lemma expand (hs : Valid s) (w : K[X] → ℝ) (n : ℕ) :
    avg K n (wt s w) = ∑ t ∈ s.powerset,
      if (prodP t).natDegree ≤ n then ∏ P ∈ t, (w P - 1) / q K ^ P.natDegree else 0 := by
  have e (a : K[X]) : wt s w a =
      ∑ t ∈ s.powerset, if prodP t ∣ a then ∏ P ∈ t, (w P - 1) else 0 := by
    unfold wt
    trans ∏ P ∈ s, (1 + (if P ∣ a then w P - 1 else 0))
    · apply prod_congr rfl
      intro p _
      split <;> ring
    rw [prod_one_add]
    apply sum_congr rfl
    intro t ht
    rw [(hs.sub (mem_powerset.mp ht)).dvd]
    split_ifs with h
    · exact prod_congr rfl fun i hi => ite_eq_left (h i hi)
    · push Not at h
      obtain ⟨p,hp,hn⟩ := h
      exact prod_eq_zero hp (ite_eq_right hn)
  unfold avg
  simp_rw [e]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro t ht
  have hv := hs.sub (mem_powerset.mp ht)
  rw [show (∑ a ∈ mon K n, if prodP t ∣ a then ∏ P ∈ t, (w P - 1) else 0) / q K ^ n = _ from
      avg_dvd hv.mon n (fun _ => ∏ P ∈ t, (w P - 1))]
  split_ifs
  · have hq := qp K
    simp only [avg, sum_const, nsmul_eq_mul, moncard, mul_div_cancel_left₀ _ (by positivity : q K ^ (n - (prodP t).natDegree) ≠ 0)]
    rw [prod_div_distrib, hv.deg, prod_pow_eq_pow_sum]
  · rfl

def phi (g : K[X]) : ℝ := Set.ncard {a : K[X] | a.degree < g.degree ∧ IsCoprime a g}
def mu (g : K[X]) : ℝ := if Squarefree g then (-1 : ℝ) ^ Set.ncard {P : K[X] | P.Monic ∧ Irreducible P ∧ P ∣ g} else 0
lemma phicard (ha : A.Monic) :
    phi A = (((mon K A.natDegree).filter (fun a => IsCoprime a A)).card : ℝ) := by
  have e : {a : K[X] | a.degree < A.degree ∧ IsCoprime a A} =
      (fun b => b - A) '' (↑((mon K A.natDegree).filter (fun a => IsCoprime a A)) : Set K[X]) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_image, mem_coe, mem_filter, mem_mon, sub_eq_iff_eq_add]
    have hc : IsCoprime (a+A) A ↔ IsCoprime a A := by
      simpa using (IsCoprime.add_mul_left_left_iff (x := a) (y := A) (z := 1))
    simp [add_comm a A, madd ha _ rfl, show IsCoprime (A+a) A ↔ IsCoprime a A by rwa [add_comm]]
  unfold phi
  rw [e, Set.ncard_image_of_injective _ sub_left_injective, Set.ncard_coe_finset]

lemma phi_prod (hs : Valid s) : phi (prodP s) = ∏ P ∈ s, (q K ^ P.natDegree - 1) := by
  have e : avg K (prodP s).natDegree (wt s (fun _ => 0)) = phi (prodP s) / q K ^ (prodP s).natDegree := by
    rw [phicard hs.mon, avg]
    congr 1
    rw [← sum_boole]
    apply sum_congr rfl
    intro a _
    unfold wt
    rw [isCoprime_comm, prodP, IsCoprime.prod_left_iff]
    split_ifs with h
    · exact prod_eq_one fun i hi => ite_eq_right ((hs i hi).2.coprime_iff_not_dvd.mp (h i hi))
    · push Not at h
      obtain ⟨p,hp,hn⟩ := h
      exact prod_eq_zero hp (ite_eq_left (by by_contra hc; exact hn ((hs p hp).2.coprime_iff_not_dvd.mpr hc)))
  rw [expand hs] at e
  have hq := qp K
  rw [← div_left_inj₀ (show q K ^ (prodP s).natDegree ≠ 0 by positivity), ← e]
  rw [hs.deg, ← prod_pow_eq_pow_sum, ← prod_div_distrib]
  trans ∏ p ∈ s, (1 + (0 - 1) / q K ^ p.natDegree)
  · rw [prod_one_add]
    exact sum_congr rfl fun t ht => ite_eq_left (by
      rw [(hs.sub (mem_powerset.mp ht)).deg]
      exact sum_le_sum_of_subset (mem_powerset.mp ht))
  · apply prod_congr rfl
    intro p _
    field_simp
    ring

omit [Fintype K] in
lemma mu_prod (hs : Valid s) : mu (prodP s) = (-1 : ℝ) ^ s.card := by
  have e : {p : K[X] | p.Monic ∧ Irreducible p ∧ p ∣ prodP s} = (s : Set K[X]) := by
    ext p
    exact ⟨fun h => (hs.mem ⟨h.1,h.2.1⟩).mp h.2.2, fun h => ⟨(hs p h).1,(hs p h).2,(hs.mem (hs p h)).mpr h⟩⟩
  rw [mu, ite_eq_left hs.sq, e, Set.ncard_coe_finset]

def w (h P : K[X]) : ℝ := if P ∣ h then 1 else -1 / (q K ^ P.natDegree - 1)
def coeff (h C : K[X]) := if IsCoprime C h then mu C / phi C else 0
lemma coeff_prod (hq : 1 < q K) (hs : Valid s) (h : K[X]) :
    coeff h (prodP s) = ∏ P ∈ s, (w h P - 1) / q K ^ P.natDegree := by
  unfold coeff
  split_ifs with hc
  · rw [mu_prod hs, phi_prod hs, ← prod_const, ← prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have he := IsCoprime.prod_left_iff.mp hc p hp
    rw [w, ite_eq_right ((hs p hp).2.coprime_iff_not_dvd.mp he)]
    have h1 := one_lt_pow₀ hq (hs p hp).pos.ne'
    have h2 : 0 < q K ^ p.natDegree - 1 := by linarith
    have h3 := qp K
    field_simp
    ring
  · rw [prodP, IsCoprime.prod_left_iff] at hc
    push Not at hc
    obtain ⟨p,hp,hn⟩ := hc
    have hd : p ∣ h := by by_contra he; exact hn ((hs p hp).2.coprime_iff_not_dvd.mpr he)
    exact (prod_eq_zero hp (by simp [w, hd])).symm
end GFGSeries
end

noncomputable section
open Polynomial Finset Filter Topology
open scoped Classical
namespace GFGSeries
variable {K : Type} [Field K] [Fintype K] {P A : K[X]} {s t : Finset K[X]}
def Covers (s : Finset K[X]) (n : ℕ) := ∀ p : K[X], Good p → p.natDegree ≤ n → p ∈ s
def slice (h : K[X]) (j : ℕ) := ∑ a ∈ mon K j, coeff h a
lemma cum (hq : 1 < q K) (hs : Valid s) (h : K[X]) {n : ℕ} (hc : Covers s n) :
    (∑ j ∈ range (n+1), slice h j) = avg K n (wt s (w h)) := by
  have e (j : ℕ) (hj : j ∈ range (n+1)) :
      slice h j = ∑ t ∈ s.powerset, if (prodP t).natDegree = j then coeff h (prodP t) else 0 := by
    rw [slice, ← sum_filter, ← sum_filter_of_ne (p := Squarefree)]
    · symm
      apply sum_bij (fun t _ => prodP t)
      · intro t ht
        obtain ⟨ht,hd⟩ := mem_filter.mp ht
        have hv := hs.sub (mem_powerset.mp ht)
        exact mem_filter.mpr ⟨mem_mon.mpr ⟨hv.mon,hd⟩,hv.sq⟩
      · intro t ht u hu he
        have ht' := mem_powerset.mp (mem_filter.mp ht).1
        have hu' := mem_powerset.mp (mem_filter.mp hu).1
        ext p
        constructor
        · intro hp
          have hg := hs p (ht' hp)
          rwa [← (hs.sub hu').mem hg, ← he, (hs.sub ht').mem hg]
        · intro hp
          have hg := hs p (hu' hp)
          rwa [← (hs.sub ht').mem hg, he, (hs.sub hu').mem hg]
      · intro a ha
        obtain ⟨ha, sq⟩ := mem_filter.mp ha
        obtain ⟨hm, hd⟩ := mem_mon.mp ha
        obtain ⟨t,hv,rfl⟩ := represent hm sq
        refine ⟨t, mem_filter.mpr ⟨mem_powerset.mpr ?_, hd⟩, rfl⟩
        intro p hp
        exact hc p (hv p hp) ((natDegree_le_of_dvd ((hv.mem (hv p hp)).mpr hp) hm.ne_zero).trans
          (hd.le.trans (Nat.le_of_lt_succ (mem_range.mp hj))))
      · exact fun _ _ => rfl
    · intro a _ hn
      by_contra he
      simp [coeff, mu, he] at hn
  rw [sum_congr rfl e, sum_comm, expand hs]
  apply sum_congr rfl
  intro t ht
  simp [coeff_prod hq (hs.sub (mem_powerset.mp ht)) h]

variable {u : Finset K[X]}
def val (u s : Finset K[X]) (h : K[X]) := wt u (fun p => if p ∈ s then w h p else 0)
def F (u s : Finset K[X]) (h : K[X]) (j : ℕ) := avg K j (val u s h)
lemma val_all (u : Finset K[X]) (h : K[X]) : val u u h = wt u (w h) := by
  funext a
  exact prod_congr rfl fun p hp => by simp [hp]
lemma F_zero (hu : Valid u) (h : K[X]) (j : ℕ) (hj : Covers u j) :
    F u ∅ h j = if j = 0 then 1 else 0 := by
  unfold F avg
  split_ifs with e
  · subst j
    have he : mon K 0 = {1} := by
      ext a
      simp only [mem_mon, mem_singleton]
      exact ⟨fun h => h.1.natDegree_eq_zero.mp h.2, by rintro rfl; simp⟩
    have ht : val u ∅ h 1 = 1 := prod_eq_one fun p hp =>
      ite_eq_right fun hd => (hu p hp).2.not_isUnit (isUnit_of_dvd_one hd)
    simp [he, ht]
  · apply div_eq_zero_iff.mpr
    left
    apply sum_eq_zero
    intro a ha
    obtain ⟨hm,hd⟩ := mem_mon.mp ha
    have hn : ¬ IsUnit a := fun hh => e (hd.symm.trans (by rw [hm.eq_one_of_isUnit hh, natDegree_one]))
    obtain ⟨p,hp,hi,hpa⟩ := exists_monic_irreducible_factor a hn
    exact prod_eq_zero (hj p ⟨hp,hi⟩ ((natDegree_le_of_dvd hpa hm.ne_zero).trans hd.le)) (by simp [hpa])

lemma val_rec (_hu : Valid u) (_hp : P ∈ u) (_hn : P ∉ s) (h a : K[X]) :
    val u (insert P s) h a - val u s h a =
      if P ∣ a then val u (insert P s) h a - val u s h a else 0 := by
  split_ifs with hd
  · rfl
  apply sub_eq_zero.mpr
  apply prod_congr rfl
  intro p _
  by_cases e : p = P
  · subst p; simp [hd]
  · simp [e]

lemma val_mul (hu : Valid u) (hp : P ∈ u) (hn : P ∉ s) (h a : K[X]) :
    val u (insert P s) h (P*a) - val u s h (P*a) =
      val u (insert P s) h a - val u s h a + w h P * val u s h a := by
  let g := val (u.erase P) s h
  have e (b : K[X]) (t : Finset K[X]) (ht : t = s ∨ t = insert P s) :
      val u t h b = (if P ∣ b then if P ∈ t then w h P else 0 else 1) * g b := by
    unfold val wt
    rw [← mul_prod_erase _ _ hp]
    congr 1
    apply prod_congr rfl
    intro p hmem
    have hne := (mem_erase.mp hmem).1
    rcases ht with rfl|rfl <;> simp [hne]
  have eg : g (P*a) = g a := by
    apply prod_congr rfl
    intro p hm
    obtain ⟨ne, hm⟩ := mem_erase.mp hm
    have hnp : ¬ p ∣ P := fun hd => ne ((hu p hm).eq (hu P hp) hd)
    simp [(hu p hm).2.prime.dvd_mul, hnp]
  rw [e _ _ (.inr rfl), e _ s (.inl rfl), e a _ (.inr rfl), e a s (.inl rfl), eg]
  by_cases hd : P ∣ a <;> simp [hd, hn]

lemma F_rec (hu : Valid u) (hp : P ∈ u) (hn : P ∉ s) (h : K[X]) (j : ℕ) :
    F u (insert P s) h j - F u s h j =
    if P.natDegree ≤ j then
      (F u (insert P s) h (j-P.natDegree) - F u s h (j-P.natDegree) + w h P * F u s h (j-P.natDegree)) /
        q K ^ P.natDegree else 0 := by
  let f := fun a => val u (insert P s) h a - val u s h a
  trans avg K j (fun a => if P ∣ a then f a else 0)
  · unfold F avg
    rw [← sub_div, ← sum_sub_distrib]
    exact congrArg (· / q K ^ j) (sum_congr rfl fun a _ => val_rec hu hp hn h a)
  rw [avg_dvd (hu P hp).1 j f]
  simp only [f, val_mul hu hp hn, avg, F, sum_add_distrib, sum_sub_distrib, ← mul_sum, add_div, sub_div, mul_div_assoc]
end GFGSeries
end

noncomputable section
open Polynomial Finset Filter Topology
open scoped Classical
namespace GFGSeries
variable {K : Type} [Field K] [Fintype K] {P A : K[X]} {s t : Finset K[X]}
variable {u : Finset K[X]}
def fac (h p : K[X]) : ℝ := 1 + w h p / (q K ^ p.natDegree - 1)
def E (u s : Finset K[X]) (h : K[X]) (j : ℕ) :=
  (∏ p ∈ s, fac h p) - ∑ i ∈ range j, F u s h i
lemma root_lower (hq : 128 ≤ q K) : 1 ≤ Real.sqrt (q K) := by
  rw [Real.le_sqrt (by norm_num) (qp K).le]
  linarith

omit [Field K] in
lemma root_upper (hq : 128 ≤ q K) : Real.sqrt (q K) ≤ (1/2) * q K := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · linarith
  · nlinarith

def z (p : K[X]) := Real.sqrt (q K) ^ p.natDegree / q K ^ p.natDegree
def b (h p : K[X]) := 2 * z p * |w h p|
lemma zp (p : K[X]) : 0 < z p := by have := qp K; unfold z; positivity
lemma bp (h p : K[X]) : 0 ≤ b h p := by have := zp p; unfold b; positivity
lemma zle (hq : 128 ≤ q K) (hp : Good P) : z P ≤ 1/2 := by
  have h := qp K
  have hu := root_upper hq
  rw [z, ← div_pow]
  exact (pow_le_of_le_one (by positivity : (0:ℝ) ≤ Real.sqrt (q K) / q K)
    (by rw [div_le_iff₀ h]; linarith) hp.pos.ne').trans (by rw [div_le_iff₀ h]; linarith)

lemma E_rec (hq : 128 ≤ q K) (hu : Valid u) (hp : P ∈ u) (hn : P ∉ s) (h : K[X]) (j : ℕ) :
    E u (insert P s) h j - E u s h j =
      (E u (insert P s) h (j-P.natDegree) - E u s h (j-P.natDegree) +
       w h P * E u s h (j-P.natDegree)) / q K ^ P.natDegree := by
  have hq' := qp K
  have hr : 1 < q K ^ P.natDegree := one_lt_pow₀ (by linarith) (hu P hp).pos.ne'
  induction j with
  | zero =>
    simp only [E, prod_insert hn, range_zero, sum_empty, sub_zero, Nat.zero_sub]
    unfold fac
    have hr' : 0 < q K ^ P.natDegree - 1 := by linarith
    field_simp
    ring
  | succ j ih =>
    have r := F_rec hu hp hn h j
    have e (t : Finset K[X]) (k : ℕ) : E u t h (k+1) = E u t h k - F u t h k := by
      rw [E, E, sum_range_succ]; ring
    rw [e, e, sub_sub_sub_comm, ih, r]
    split_ifs with hj
    · rw [show j+1-P.natDegree = (j-P.natDegree)+1 by omega, e, e]; ring
    · rw [show j+1-P.natDegree = 0 by omega, show j-P.natDegree = 0 by omega, sub_zero]

lemma E_step (hq : 128 ≤ q K) (hu : Valid u) (hp : P ∈ u) (hn : P ∉ s) (h : K[X])
    (j : ℕ) (hc : Covers u j) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ k ≤ j, |E u s h k| * Real.sqrt (q K) ^ k ≤ B) :
    |E u (insert P s) h j - E u s h j| * Real.sqrt (q K) ^ j ≤ b h P * B := by
  let D := fun k => E u (insert P s) h k - E u s h k
  have hq' := qp K
  have hz := zp P
  have hz' := zle hq (hu P hp)
  have hd := (hu P hp).pos
  have h0 : |D 0| * Real.sqrt (q K) ^ 0 ≤ b h P * B := by
    have he : D 0 = w h P * E u s h 0 / (q K ^ P.natDegree - 1) := by
      simp only [D,E, prod_insert hn, range_zero, sum_empty, sub_zero]
      unfold fac; ring
    have hr : 128 ≤ q K ^ P.natDegree := hq.trans (le_self_pow₀ (by linarith) hd.ne')
    have hr' : 0 < q K ^ P.natDegree - 1 := by linarith
    rw [he, pow_zero, mul_one, abs_div, abs_mul, abs_of_pos hr', b]
    have hk := hb 0 (Nat.zero_le _)
    simp only [pow_zero, mul_one] at hk
    have hl : 1 / (q K ^ P.natDegree - 1) ≤ 2 * z P := by
      have he : (1:ℝ) ≤ Real.sqrt (q K) ^ P.natDegree := one_le_pow₀ (root_lower hq)
      rw [z, ← mul_div_assoc, div_le_div_iff₀ hr' (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right he hr'.le]
    calc
      _ = 1 / (q K ^ P.natDegree - 1) * |w h P| * |E u s h 0| := by ring
      _ ≤ _ := by gcongr
  change |D j| * Real.sqrt (q K) ^ j ≤ _
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases he : j = 0
    · exact he.symm ▸ h0
    let k := j-P.natDegree
    have hk : k < j := by unfold k; omega
    have hi := ih k hk (fun p h1 h2 => hc p h1 (by omega)) (fun i h1 => hb i (by omega))
    have h2 := hb k hk.le
    have e : D j = (D k + w h P * E u s h k) / q K ^ P.natDegree := E_rec hq hu hp hn h j
    rw [e, abs_div, abs_of_pos (by positivity : 0 < q K ^ P.natDegree)]
    calc
      _ ≤ (|D k| + |w h P| * |E u s h k|) / q K ^ P.natDegree * Real.sqrt (q K) ^ (k + P.natDegree) := by
        rw [← abs_mul]
        gcongr
        · exact abs_add_le ..
        · exact root_lower hq
        · unfold k; omega
      _ = (|D k| * Real.sqrt (q K) ^ k + |w h P| * (|E u s h k| * Real.sqrt (q K) ^ k)) * z P := by rw [pow_add,z]; ring
      _ ≤ (b h P * B + |w h P| * B) * z P := by gcongr
      _ = (z P + 1/2) * (b h P * B) := by unfold b; ring
      _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (bp ..) hB) (by linarith)

lemma E_bound (hq : 128 ≤ q K) (hu : Valid u) (hs : s ⊆ u) (h : K[X])
    (j : ℕ) (hc : Covers u j) :
    |E u s h j| * Real.sqrt (q K) ^ j ≤ ∏ p ∈ s, (1 + b h p) := by
  induction s using Finset.induction_on generalizing j with
  | empty =>
    have e (i : ℕ) (hi : i ∈ range j) := F_zero hu h i (fun p h1 h2 =>
      hc p h1 (h2.trans (mem_range.mp hi).le))
    rw [E, sum_congr rfl e]
    cases j <;> simp
  | @insert p s hn ih =>
    have hp := hs (mem_insert_self ..)
    have hs' := (subset_insert p s).trans hs
    let B := ∏ r ∈ s, (1 + b h r)
    have hB : 0 ≤ B := prod_nonneg fun i _ => add_nonneg zero_le_one (bp ..)
    have hb (k : ℕ) (hk : k ≤ j) := ih hs' k (fun r h1 h2 => hc r h1 (h2.trans hk))
    have he := E_step hq hu hp hn h j hc B hB hb
    rw [prod_insert hn, add_mul, one_mul, add_comm]
    calc
      _ ≤ (|E u (insert p s) h j - E u s h j| + |E u s h j|) * Real.sqrt (q K) ^ j := by
        gcongr; simpa using abs_add_le (E u (insert p s) h j - E u s h j) (E u s h j)
      _ ≤ _ := by rw [add_mul]; exact add_le_add he (hb j le_rfl)
end GFGSeries
end

noncomputable section
open Polynomial Finset Filter Topology
open scoped Classical
namespace GFGSeries
variable {K : Type} [Field K] [Fintype K] {P A : K[X]} {s t : Finset K[X]}
lemma hr128 (hq : 128 ≤ q K) (hp : Good P) : 128 ≤ q K ^ P.natDegree :=
  hq.trans (le_self_pow₀ (by linarith) hp.pos.ne')

lemma bsum (hq : 128 ≤ q K) (hs : Valid s) (h : K[X]) (hh : h ≠ 0) :
    ∑ p ∈ s, b h p ≤ h.natDegree + (8 : ℝ) := by
  have hq' := qp K
  have hroot := root_upper hq
  rw [← sum_filter_add_sum_filter_not s (fun p => p ∣ h)]
  apply add_le_add
  · have hv := hs.sub (filter_subset (fun p => p ∣ h) s)
    have hd := natDegree_le_of_dvd (hv.dvd.mpr (fun p hp => (mem_filter.mp hp).2)) hh
    rw [hv.deg] at hd
    refine le_trans ?_ (Nat.cast_le.mpr hd)
    rw [Nat.cast_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have hz := zle hq (hs p hp)
    have h1 : (1 : ℝ) ≤ p.natDegree := by exact_mod_cast (hs p hp).pos
    rw [b,w, ite_eq_left he, abs_one]; linarith
  · let t := s.filter fun p => ¬p ∣ h
    let r := range (t.sup Polynomial.natDegree + 1)
    have he (p : K[X]) (hp : p ∈ t) : p.natDegree ∈ r :=
      mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Polynomial.natDegree) hp))
    rw [← sum_fiberwise_of_maps_to he]
    calc
      _ ≤ ∑ j ∈ r, 4 * ((1:ℝ)/2) ^ j := by
        apply sum_le_sum
        intro j _
        have sub : (t.filter fun p => p.natDegree = j) ⊆ mon K j := by
          intro p hp
          obtain ⟨hp,hd⟩ := mem_filter.mp hp
          exact mem_mon.mpr ⟨(hs p (mem_filter.mp hp).1).1, hd⟩
        calc
          _ ≤ ∑ _p ∈ t.filter (fun p => p.natDegree = j), 4 * ((1:ℝ)/2) ^ j / q K ^ j := by
            apply sum_le_sum
            intro p hp
            obtain ⟨hp,hd⟩ := mem_filter.mp hp
            obtain ⟨hp,hn⟩ := mem_filter.mp hp
            have hr := hr128 hq (hs p hp)
            have hr' : 0 < q K ^ p.natDegree - 1 := by linarith
            have h1 : z p ≤ ((1:ℝ)/2) ^ j := by
              rw [z, ← div_pow, hd]
              apply pow_le_pow_left₀ (by positivity)
              rw [div_le_iff₀ hq']; linarith
            have h2 : |w h p| ≤ 2 / q K ^ j := by
              rw [w, ite_eq_right hn, abs_div, abs_neg, abs_one, abs_of_pos hr', ← hd,
                div_le_div_iff₀ hr' (by positivity)]
              linarith
            have h3 := zp p
            rw [b]
            calc
              _ ≤ 2 * ((1:ℝ)/2) ^ j * (2 / q K ^ j) := by gcongr
              _ = _ := by ring
          _ ≤ ∑ _p ∈ mon K j, 4 * ((1:ℝ)/2) ^ j / q K ^ j :=
            sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
          _ = _ := by rw [sum_const, nsmul_eq_mul, moncard]; field_simp
      _ ≤ 8 := by
        rw [← mul_sum]
        have h1 := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
        have h2 := h1.summable.sum_le_tsum
          r (fun i _ => by positivity)
        rw [h1.tsum_eq] at h2
        linarith

def localF (h p : K[X]) := if Good p then fac h p else 1
lemma mult (hq : 128 ≤ q K) (h : K[X]) (hh : h ≠ 0) : Multipliable (localF h) := by
  have e : localF h = fun p => 1 + (localF h p - 1) := by ext; ring
  rw [e]
  apply multipliable_one_add_of_summable
  apply summable_of_sum_le (c := h.natDegree + (8:ℝ)) (fun i => norm_nonneg _)
  intro u
  have hv : Valid (u.filter Good) := fun p hp => (mem_filter.mp hp).2
  refine le_trans ?_ (bsum hq hv h hh)
  rw [← sum_filter_of_ne (s := u) (p := Good) (by
    intro p _ hn
    by_contra he
    simp [localF,he] at hn)]
  apply sum_le_sum
  intro p hp
  have hg := hv p hp
  have hr := hr128 hq hg
  have hr' : 0 < q K ^ p.natDegree - 1 := by linarith
  have hq' := qp K
  rw [Real.norm_eq_abs, localF, ite_eq_left hg, fac, add_sub_cancel_left, abs_div, abs_of_pos hr', b]
  have he : (1:ℝ) ≤ Real.sqrt (q K) ^ p.natDegree := one_le_pow₀ (root_lower hq)
  rw [div_eq_mul_one_div, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [z, ← mul_div_assoc, div_le_div_iff₀ hr' (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right he hr'.le]

lemma prod_bound (hq : 128 ≤ q K) (hs : Valid s) (h : K[X]) (hh : h ≠ 0) :
    ∏ p ∈ s, (1 + b h p) ≤ Real.exp (h.natDegree + 8) := by
  refine le_trans ?_ (Real.exp_le_exp.mpr (bsum hq hs h hh))
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (bp h p))
  exact fun p _ => by simpa [add_comm] using Real.add_one_le_exp (b h p)

lemma limit_bound (hq : 128 ≤ q K) (h : K[X]) (hh : h ≠ 0) (j : ℕ) :
    |(∏' p, localF h p) - ∑ i ∈ range j, (∑ k ∈ range (i+1), slice h k)| * Real.sqrt (q K) ^ j ≤
      Real.exp (h.natDegree + 8) := by
  let small := (range (j+1)).biUnion (mon K)
  have ht := (mult hq h hh).hasProd
  unfold HasProd at ht
  apply le_of_tendsto ((ht.sub_const _).abs.mul_const _)
  filter_upwards [eventually_ge_atTop small] with u hu
  let s := u.filter Good
  have hs : Valid s := fun p hp => (mem_filter.mp hp).2
  have hc : Covers s j := fun p hp hd => mem_filter.mpr ⟨hu (mem_biUnion.mpr
    ⟨p.natDegree, mem_range.mpr (by omega), mem_mon.mpr ⟨hp.1,rfl⟩⟩),hp⟩
  have he : ∏ p ∈ u, localF h p = ∏ p ∈ s, fac h p := by simp only [s, prod_filter, localF]
  have hF (i : ℕ) (hi : i ∈ range j) : ∑ k ∈ range (i+1), slice h k = F s s h i := by
    rw [cum (by linarith : 1 < q K) hs h (fun p hp hd => hc p hp (hd.trans (mem_range.mp hi).le)),
      F, val_all]
  have hh' := (E_bound hq hs (Subset.rfl) h j hc).trans (prod_bound hq hs h hh)
  rw [he, sum_congr rfl hF]
  exact hh'
end GFGSeries
end

noncomputable section
open Polynomial Finset Filter Topology
open scoped Classical
namespace GFGSeries
variable {K : Type} [Field K] [Fintype K] {P A : K[X]} {s t : Finset K[X]}
lemma weighted (f : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ range (m+1), (j:ℝ) * f j) =
    (m:ℝ) * (∑ j ∈ range (m+1), f j) - ∑ i ∈ range m, ∑ j ∈ range (i+1), f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ _ (m+1), ih, sum_range_succ f (m+1),
      sum_range_succ (fun i => ∑ j ∈ range (i+1), f j) m, Nat.cast_succ]
    ring

lemma error (hq : 128 ≤ q K) (h : K[X]) (hh : h ≠ 0) (m : ℕ) :
    |(∑ j ∈ range (m+1), (j:ℝ) * slice h j) + ∏' p, localF h p| * Real.sqrt (q K) ^ m ≤
      (2 * m + 1) * Real.exp (h.natDegree + 8) := by
  let r := fun k => (∏' p, localF h p) - ∑ i ∈ range k, ∑ j ∈ range (i+1), slice h j
  have e : (∑ j ∈ range (m+1), (j:ℝ) * slice h j) + ∏' p, localF h p =
      ((m:ℝ)+1) * r m - (m:ℝ) * r (m+1) := by
    rw [weighted]
    unfold r
    rw [sum_range_succ (fun i => ∑ j ∈ range (i+1), slice h j) m]
    ring
  rw [e]
  have h1 : |r m| * Real.sqrt (q K) ^ m ≤ Real.exp (h.natDegree + 8) := limit_bound hq h hh m
  have h2 : |r (m+1)| * Real.sqrt (q K) ^ m ≤ Real.exp (h.natDegree + 8) := by
    refine le_trans ?_ (limit_bound hq h hh (m+1))
    change _ ≤ |r (m+1)| * Real.sqrt (q K) ^ (m+1)
    gcongr <;> first | exact root_lower hq | omega
  calc
    _ ≤ (|((m:ℝ)+1) * r m| + |(m:ℝ) * r (m+1)|) * Real.sqrt (q K) ^ m :=
      mul_le_mul_of_nonneg_right (abs_sub ..) (by positivity)
    _ = ((m:ℝ)+1) * (|r m| * Real.sqrt (q K) ^ m) + (m:ℝ) * (|r (m+1)| * Real.sqrt (q K) ^ m) := by
      simp only [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ m+1), abs_of_nonneg (by positivity : (0:ℝ) ≤ m)]
      ring
    _ ≤ ((m:ℝ)+1) * Real.exp (h.natDegree + 8) + (m:ℝ) * Real.exp (h.natDegree + 8) := by gcongr
    _ = _ := by ring

lemma factor_eq (hq : 128 ≤ q K) (h p : K[X]) :
    (if p.Monic ∧ Irreducible p then (if p ∣ h then q K ^ p.natDegree / (q K ^ p.natDegree - 1)
     else 1 - 1 / (q K ^ p.natDegree - 1) ^ 2) else 1) = localF h p := by
  unfold localF Good fac w
  split_ifs with hp hd
  · have hr := hr128 hq (show Good p from hp)
    have hr' : 0 < q K ^ p.natDegree - 1 := by linarith
    field_simp; ring
  · rw [div_div, ← sq]; ring
  · rfl

end GFGSeries
end
end

/- Marks -/
section
open Polynomial Finset
open scoped Classical

namespace GFG
noncomputable section
variable {F : Type} [Field F] [Fintype F] {n d k : ℕ}

open GFGSeries (Valid prodP)
variable {s : Finset F[X]} {p : F[X]}

def logSum (W : F[X] →* ℂ) (n : ℕ) := ∑ f ∈ M F n, (L f : ℂ) * W f

end
end GFG
end
