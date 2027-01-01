import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.BruhatCells
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.GroupTheory.Index

/- Inlined from the local atk_lang_v2_p1W/OpenParam.lean. -/
namespace ConstantTerm
open AdelicHN GlobalSeries Unfold
open scoped Classical
noncomputable section
variable {A F : Type} [CommRing A] [Field F] {φ : F →+* A} {m : ℕ}
  {K : Subgroup (Big m A)} {f : Big m A → ℂ}

abbrev rats {G : Type} [Group G] (Γ N : Subgroup G) := Γ.comap N.subtype
abbrev Urat (φ : F →+* A) (m : ℕ) := rats (rationals φ (m+m)) (Mid A m)
abbrev OpenIx (φ : F →+* A) (m : ℕ) :=
  Fiber (rationals φ (m+m)) (Para m A) (Mid A m) (openClass φ m)

def openRep (a : Urat φ m) : rationals φ (m+m) :=
  ⟨a.val.val⁻¹ * weyl m A,Subgroup.mul_mem _ (Subgroup.inv_mem _ a.property) weyl_rat⟩

def openIndex (a : Urat φ m) : OpenIx φ m :=
  ⟨QuotientGroup.mk (openRep a),by
    apply Quotient.sound
    let b : (Mid A m).subgroupOf (rationals φ (m+m)) :=
      ⟨⟨a.val.val⁻¹,Subgroup.inv_mem _ a.property⟩,Subgroup.inv_mem _ a.val.property⟩
    exact ⟨b,rfl⟩⟩

lemma bijective_open : Function.Bijective (openIndex (φ := φ) (m := m)) := by
  constructor
  · intro a b he
    have h := QuotientGroup.eq.mp
      (show (QuotientGroup.mk (openRep a) : midIndex φ m) = QuotientGroup.mk (openRep b) from
        congrArg Subtype.val he)
    have e : (a.val.val⁻¹*weyl m A)⁻¹ * (b.val.val⁻¹*weyl m A) ∈ Para m A := h.1
    rw [mul_inv_rev,inv_inv,weyl_inv,← mul_assoc,mul_assoc (weyl m A)] at e
    exact Subtype.ext (Subtype.ext (mul_inv_eq_one.mp (transversal
      (Subgroup.mul_mem _ a.val.property (Subgroup.inv_mem _ b.val.property)) e)))
  · intro i
    let w : rationals φ (m+m) := ⟨weyl m A,weyl_rat⟩
    obtain ⟨b,hb⟩ := from_class (d := w) (c := openClass φ m) rfl i
    let a : Urat φ m := ⟨⟨b.val.val,b.property⟩,b.val.property⟩
    refine ⟨a⁻¹,Subtype.ext ?_⟩
    have h : openRep a⁻¹ = b.val*w := Subtype.ext (show (b.val.val⁻¹)⁻¹ * weyl m A =
      b.val.val * weyl m A by rw [inv_inv])
    exact (congrArg QuotientGroup.mk h).trans hb.symm

def openEquiv (φ : F →+* A) (m : ℕ) : Urat φ m ≃ OpenIx φ m :=
  Equiv.ofBijective openIndex bijective_open

def wave (φ : F →+* A) (f : Big m A → ℂ) (x : Big m A) (a : Urat φ m) :=
  f (weyl m A * (a.val.val*x))

lemma at_open (hf : Seed φ K f) (x : Big m A) (a : Urat φ m) :
    atRep (rationals φ (m+m)) (Para m A) f x ((openEquiv φ m) a).val = wave φ f x a := by
  change atRep _ _ _ _ (QuotientGroup.mk (openRep a)) = _
  rw [atRep_mk hf.left]
  change (f ((a.val.val⁻¹ * weyl m A)⁻¹ * x)) = _
  rw [mul_inv_rev,inv_inv,weyl_inv,mul_assoc]
  rfl

theorem open_sum (hf : Seed φ K f) (x : Big m A) :
    HasSum (wave φ f x) (part (rationals φ (m+m)) (Para m A) (Mid A m) f (openClass φ m) x) := by
  have h : HasSum (fun i : OpenIx φ m => atRep (rationals φ (m+m)) (Para m A) f x i.val)
      (part (rationals φ (m+m)) (Para m A) (Mid A m) f (openClass φ m) x) :=
    ((hf.summable x).subtype _).hasSum
  exact ((openEquiv φ m).hasSum_iff.mpr h).congr_fun (fun a => (at_open hf x a).symm)

end
end ConstantTerm

/- Inlined from the local atk_lang_v2_p1W/Density.lean. -/
namespace StripMeasure
open Unfold GlobalEis
open scoped Classical
noncomputable section
variable {V : Type} [Group V] (R L : Subgroup V)

def density (R L : Subgroup V) : ℂ :=
  (Nat.card ↥(R ⊓ L) : ℂ) / ((R ⊔ L).index : ℂ)

def normSum (R L : Subgroup V) (f : V → ℂ) :=
  density R L * ∑' j : V ⧸ L, f j.out

abbrev Fd (R L : Subgroup V) := R ⧸ L.subgroupOf R

def flat (p : (V ⧸ (R ⊔ L)) × Fd R L) : V ⧸ L :=
  QuotientGroup.mk (p.1.out * p.2.out.val)

lemma flat_out (i : V ⧸ (R ⊔ L)) (a : R) :
    flat R L (i,QuotientGroup.mk a) = QuotientGroup.mk (i.out * a.val) := by
  let j : Fd R L := QuotientGroup.mk a
  have he : j.out⁻¹ * a ∈ L.subgroupOf R := QuotientGroup.eq.mp (QuotientGroup.out_eq' j)
  apply QuotientGroup.eq.mpr
  change (i.out*j.out.val)⁻¹ * (i.out*a.val) ∈ L
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  exact he

lemma bijective_flat (hc : ∀ x y : V, x*y = y*x) : Function.Bijective (flat R L) := by
  let : L.Normal := ⟨fun a ha b => by rw [hc b a,mul_inv_cancel_right]; exact ha⟩
  constructor
  · rintro ⟨i,a⟩ ⟨j,b⟩ he
    have h : (i.out*a.out.val)⁻¹ * (j.out*b.out.val) ∈ L := QuotientGroup.eq.mp he
    have red (x : V ⧸ (R ⊔ L)) (u : R) :
        (QuotientGroup.mk (x.out*u.val) : V ⧸ (R ⊔ L)) = x := by
      refine Eq.trans ?_ (QuotientGroup.out_eq' x)
      symm
      apply QuotientGroup.eq.mpr
      rw [inv_mul_cancel_left]
      exact (le_sup_left : R ≤ R ⊔ L) u.property
    have e : i = j := (red i a.out).symm.trans ((QuotientGroup.eq.mpr
      ((le_sup_right : L ≤ R ⊔ L) h)).trans (red j b.out))
    subst j
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left] at h
    have ha : a.out⁻¹*b.out ∈ L.subgroupOf R := h
    exact Prod.ext rfl ((QuotientGroup.out_eq' a).symm.trans
      ((QuotientGroup.eq.mpr ha).trans (QuotientGroup.out_eq' b)))
  · intro j
    let i : V ⧸ (R ⊔ L) := QuotientGroup.mk j.out
    have hi : i.out⁻¹*j.out ∈ R ⊔ L := QuotientGroup.eq.mp (QuotientGroup.out_eq' i)
    obtain ⟨a,ha,b,hb,e⟩ := Subgroup.mem_sup_of_normal_right.mp hi
    refine ⟨(i,QuotientGroup.mk (⟨a,ha⟩ : R)),?_⟩
    rw [flat_out]
    refine Eq.trans ?_ (QuotientGroup.out_eq' j)
    apply QuotientGroup.eq.mpr
    change (i.out*a)⁻¹*j.out ∈ L
    rw [mul_inv_rev,mul_assoc,← e,inv_mul_cancel_left]
    exact hb

lemma card_inter : Nat.card (L.subgroupOf R) = Nat.card ↥(R ⊓ L) := by
  let e : (L.subgroupOf R) ≃ ↥(R ⊓ L) := {
    toFun := fun a => ⟨a.val.val,a.val.property,a.property⟩
    invFun := fun a => ⟨⟨a.val,a.property.1⟩,a.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact Nat.card_congr e

lemma periodic {f : V → ℂ} (h : ∀ l ∈ L, ∀ x, f (x*l) = f x) (x : V) :
    f (QuotientGroup.mk (s := L) x).out = f x := by
  let j : V ⧸ L := QuotientGroup.mk x
  have he : j.out⁻¹*x ∈ L := QuotientGroup.eq.mp (QuotientGroup.out_eq' j)
  simpa using (h _ he j.out).symm

theorem normalize (hc : ∀ x y : V, x*y = y*x) [Finite (V ⧸ (R ⊔ L))]
    [Finite (L.subgroupOf R)] (f : V → ℂ) (h : ∀ l ∈ L, ∀ x, f (x*l) = f x)
    (hs : ∀ i : V ⧸ (R ⊔ L), Summable (fun a : R => f (i.out * a.val))) :
    mean (fun i : V ⧸ (R ⊔ L) => ∑' a : R, f (i.out * a.val)) = normSum R L f ∧
    Summable (fun j : V ⧸ L => f j.out) := by
  let D := L.subgroupOf R
  let I := V ⧸ (R ⊔ L)
  let T := Fd R L
  let e := Equiv.ofBijective _ (bijective_flat R L hc)
  let c : ℂ := Nat.card D
  have hc' : c ≠ 0 := by unfold c; exact_mod_cast (Nat.card_pos (α := D)).ne'
  let F : I × T → ℂ := fun p => f (p.1.out * p.2.out.val)
  have single (i : I) : HasSum (fun t : T => c * F (i,t)) (∑' a : R, f (i.out*a.val)) := by
    have hh := (Unfold.split D).hasSum_iff.mpr (hs i).hasSum
    apply hh.prod_fiberwise
    intro t
    let := Fintype.ofFinite D
    rw [show c = (Fintype.card D : ℂ) by simp [c,Nat.card_eq_fintype_card]]
    have hcst := hasSum_fintype (fun _ : D => F (i,t))
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hcst
    apply hcst.congr_fun
    intro b
    change f (i.out * (t.out.val*b.val.val)) = F (i,t)
    rw [← mul_assoc,h _ (show b.val.val ∈ L from b.property)]
  have row (i : I) : Summable (fun t : T => F (i,t)) := by
    simpa [hc',← mul_assoc] using ((single i).summable.mul_left c⁻¹)
  have sum : Summable F := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun x => norm_nonneg (F x))).2
    let := Fintype.ofFinite I
    exact ⟨fun i => (row i).norm,Summable.of_finite⟩
  have eq : (fun p => f (e p).out) = F := funext fun p => periodic L h _
  have fin : Summable (fun j : V ⧸ L => f j.out) := e.summable_iff.mp (by rw [Function.comp_def,eq]; exact sum)
  refine ⟨?_,fin⟩
  have hi (i : I) : (∑' a : R, f (i.out*a.val)) = c * ∑' t : T, F (i,t) := by
    rw [← tsum_mul_left,(single i).tsum_eq]
  rw [normSum,density,← card_inter,← e.tsum_eq (fun j => f j.out),eq,sum.tsum_prod,mean]
  simp only [hi,tsum_mul_left]
  change _ = c / (Nat.card I : ℂ) * _
  ring

theorem refine_index (hc : ∀ x y : V, x*y = y*x) {B : Subgroup V} (hl : L ≤ B) :
    L.relIndex B * (R ⊔ B).index * Nat.card ↥(R ⊓ L) =
      Nat.card ↥(R ⊓ B) * (R ⊔ L).index := by
  let norm (U : Subgroup V) : U.Normal :=
    ⟨fun a ha b => by rw [hc b a,mul_inv_cancel_right]; exact ha⟩
  let := norm L
  let := norm (R ⊔ L)
  have hi := Subgroup.relIndex_inf_mul_relIndex L (R ⊔ L) B
  have e : (R ⊔ L) ⊓ B = (R ⊓ B) ⊔ L := by
    apply le_antisymm
    · rintro x ⟨hx,hb⟩
      obtain ⟨a,ha,b,hb',rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
      exact Subgroup.mem_sup_of_normal_right.mpr ⟨a,⟨ha,(B.mul_mem_cancel_right (hl hb')).mp hb⟩,b,hb',rfl⟩
    · exact sup_le (le_inf (inf_le_left.trans le_sup_left) inf_le_right)
        (le_inf le_sup_right hl)
  rw [inf_of_le_left (le_sup_right : L ≤ R ⊔ L),e,Subgroup.relIndex_sup_right] at hi
  have hj := Subgroup.relIndex_mul_index (sup_le_sup_left hl R)
  rw [show R ⊔ B = B ⊔ (R ⊔ L) by
    rw [← sup_assoc,sup_comm B R,sup_assoc,sup_eq_left.mpr hl],Subgroup.relIndex_sup_right,
    ← sup_assoc,sup_comm B R,sup_assoc,sup_eq_left.mpr hl] at hj
  have hk := Subgroup.relIndex_mul_card L (R ⊓ B)
  rw [← inf_assoc,inf_comm L R,inf_assoc,inf_of_le_left hl] at hk
  rw [← hi,← hj,← hk]
  ring

theorem refine_density (hc : ∀ x y : V, x*y = y*x) {B : Subgroup V} (hl : L ≤ B)
    [Finite (V ⧸ (R ⊔ L))] [Finite (V ⧸ (R ⊔ B))] :
    (L.relIndex B : ℂ) * density R L = density R B := by
  have hn : ((R ⊔ L).index : ℂ) ≠ 0 := by
    unfold Subgroup.index
    exact_mod_cast Nat.card_pos.ne'
  have hb : ((R ⊔ B).index : ℂ) ≠ 0 := by
    unfold Subgroup.index
    exact_mod_cast Nat.card_pos.ne'
  rw [density,density,← mul_div_assoc,div_eq_div_iff hn hb,mul_right_comm]
  exact_mod_cast refine_index R L hc hl

end
end StripMeasure

/- Inlined from the local atk_lang_v2_p1W/OpenIntegral.lean. -/
namespace ConstantTerm
open GlobalSeries AdelicHN Unfold StripMeasure MulAction
open scoped Classical
noncomputable section
variable {G : Type} [Group G]

def lattice (K N : Subgroup G) (x : G) :=
  (K.map (MulAut.conj x).toMonoidHom).comap N.subtype

lemma lattice_mem {K N : Subgroup G} {x : G} {u : N} :
    u ∈ lattice K N x ↔ x⁻¹*u.val*x ∈ K := by
  change (∃ k ∈ K, x*k*x⁻¹ = u.val) ↔ _
  constructor
  · rintro ⟨k,hk,e⟩
    rwa [← e,show x⁻¹ * (x * k * x⁻¹) * x = k by group]
  · exact fun h => ⟨_,h,by group⟩

lemma finite_intersection {Γ K : Subgroup G} (N : Subgroup G) (g : G)
    (hΓ : ∀ x : G ⧸ K, Finite (stabilizer Γ x)) :
    Finite ((lattice K N g).subgroupOf (rats Γ N)) := by
  let T := (lattice K N g).subgroupOf (rats Γ N)
  let X := stabilizer Γ (base K g)
  have ht : Finite X := hΓ _
  let j : T → X := fun u => ⟨⟨u.val.val.val,u.val.property⟩,(level_stab K N g u.val.val).mp u.property⟩
  exact Finite.of_injective j fun a b h =>
    Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun t : X => t.val.val) h)))

variable {A F : Type} [CommRing A] [Field F] {φ : F →+* A} {m : ℕ}
  {K : Subgroup (Big m A)} {f : Big m A → ℂ}

def massN (φ : F →+* A) (K : Subgroup (Big m A)) (g : Big m A) :=
  density (Urat φ m) (lattice K (Mid A m) g)

def seriesN (K : Subgroup (Big m A)) (f : Big m A → ℂ) (g : Big m A) (i : Mid A m ⧸ lattice K (Mid A m) g) :=
  f (weyl m A * (i.out.val*g))

theorem open_integral (hf : Seed φ K f)
    (hΓ : ∀ x : Big m A ⧸ K, Finite (stabilizer (rationals φ (m+m)) x))
    (g : Big m A) [Finite (J (rationals φ (m+m)) K (Mid A m) g)] :
    openTerm φ K f g = massN φ K g * ∑' i, seriesN K f g i ∧
    Summable (seriesN K f g) := by
  let Γ := rationals φ (m+m)
  let N := Mid A m
  let R := Urat φ m
  let L := lattice K N g
  let V := J Γ K N g
  let F : N → ℂ := fun u => f (weyl m A * (u.val * g))
  have per (l : N) (hl : l ∈ L) (x : N) : F (x*l) = F x := by
    change f (weyl m A * (x.val*l.val*g)) = _
    rw [show weyl m A * (x.val*l.val*g) = weyl m A * (x.val*g) * (g⁻¹*l.val*g) by group,
      hf.right _ (lattice_mem.mp hl)]
  have H (i : V) : HasSum (fun a : R => F (i.out*a.val))
      (part Γ (Para m A) N f (openClass φ m) (i.out.val*g)) := by
    apply (open_sum hf _).congr_fun
    intro a
    rw [radicals_commute]
    exact congrArg (fun z => f (weyl m A * z)) (mul_assoc a.val.val i.out.val g)
  have fin : Finite (N ⧸ (R ⊔ L)) := (inferInstance : Finite (J Γ K N g))
  have stab : Finite (L.subgroupOf R) := finite_intersection N g hΓ
  obtain ⟨e,sm⟩ := normalize R L radicals_commute F per (fun i => (H i).summable)
  refine ⟨?_,sm⟩
  change openTerm φ K f g = normSum R L F
  rw [← e]
  exact congrArg GlobalEis.mean (funext fun i => (H i).tsum_eq.symm)

end
end ConstantTerm

/- Inlined from the local atk_lang_v2_p1W/Transport.lean. -/
namespace ConstantTerm
open AdelicHN GlobalSeries Unfold StripMeasure
open scoped Classical
noncomputable section
variable {G : Type} [Group G] {N P K Γ : Subgroup G}

def action (h : ∀ a ∈ P, ∀ u ∈ N, a*u*a⁻¹ ∈ N) {a : G} (ha : a ∈ P) : N ≃* N where
  toFun u := ⟨a*u.val*a⁻¹,h _ ha _ u.property⟩
  invFun u := ⟨a⁻¹*u.val*a,by simpa using h _ (P.inv_mem ha) _ u.property⟩
  left_inv u := Subtype.ext (show a⁻¹*(a*u.val*a⁻¹)*a = u.val by group)
  right_inv u := Subtype.ext (show a*(a⁻¹*u.val*a)*a⁻¹ = u.val by group)
  map_mul' u v := Subtype.ext (show a*(u.val*v.val)*a⁻¹ = a*u.val*a⁻¹*(a*v.val*a⁻¹) by group)

lemma move_lattice (h : ∀ a ∈ P, ∀ u ∈ N, a*u*a⁻¹ ∈ N)
    {a : G} (ha : a ∈ P) (x : G) :
    lattice K N (a*x) = (lattice K N x).map (action h ha).toMonoidHom := by
  ext u
  rw [lattice_mem]
  constructor
  · intro hu
    refine ⟨(action h ha).symm u,lattice_mem.mpr ?_,(action h ha).apply_symm_apply u⟩
    change x⁻¹*(a⁻¹*u.val*a)*x ∈ K
    rwa [show x⁻¹*(a⁻¹*u.val*a)*x = (a*x)⁻¹*u.val*(a*x) by group]
  · rintro ⟨v,hv,rfl⟩
    change (a*x)⁻¹*(a*v.val*a⁻¹)*(a*x) ∈ K
    rw [show (a*x)⁻¹*(a*v.val*a⁻¹)*(a*x) = x⁻¹*v.val*x by group]
    exact lattice_mem.mp hv

lemma move_rats (h : ∀ a ∈ P, ∀ u ∈ N, a*u*a⁻¹ ∈ N)
    {a : G} (ha : a ∈ P) (hr : a ∈ Γ) :
    (rats Γ N).map (action h ha).toMonoidHom = rats Γ N := by
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact Γ.mul_mem (Γ.mul_mem hr hv) (Γ.inv_mem hr)
  · intro hu
    exact ⟨(action h ha).symm u,Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hr) hu) hr,
      (action h ha).apply_symm_apply u⟩

lemma map_density (R L : Subgroup G) (e : G ≃* G) :
    density (R.map e.toMonoidHom) (L.map e.toMonoidHom) = density R L := by
  have h1 : (R.map e.toMonoidHom ⊔ L.map e.toMonoidHom).index = (R ⊔ L).index := by
    rw [← Subgroup.map_sup]
    exact Subgroup.index_map_of_bijective (f := e.toMonoidHom) e.bijective _
  rw [density,density,h1,← Subgroup.map_inf R L e.toMonoidHom e.injective]
  rw [Nat.card_congr (Subgroup.equivMapOfInjective (R ⊓ L) e.toMonoidHom e.injective).toEquiv]

lemma move_density (h : ∀ a ∈ P, ∀ u ∈ N, a*u*a⁻¹ ∈ N)
    {a : G} (ha : a ∈ P) (hr : a ∈ Γ) (x : G) :
    density (rats Γ N) (lattice K N (a*x)) = density (rats Γ N) (lattice K N x) := by
  rw [move_lattice h ha,← move_rats h ha hr]
  rw [map_density,move_rats h ha hr]

lemma change_level (h : ∀ a ∈ P, ∀ u ∈ N, a*u*a⁻¹ ∈ N)
    (hc : ∀ x y : N, x*y = y*x)
    {B : Subgroup G} (hK : K ≤ B) (hind : (K.subgroupOf B).FiniteIndex)
    (hk : ∀ g, Finite (J Γ K N g)) (hb : ∀ g, Finite (J Γ B N g))
    {a : G} (ha : a ∈ P) (x : G) (c : ℂ)
    (he : density (rats Γ N) (lattice B N (a*x)) = c * density (rats Γ N) (lattice B N x)) :
    density (rats Γ N) (lattice K N (a*x)) = c * density (rats Γ N) (lattice K N x) := by
  have inc (g : G) : lattice K N g ≤ lattice B N g :=
    fun _ hy => lattice_mem.mpr (hK (lattice_mem.mp hy))
  have hn : (lattice K N x).relIndex (lattice B N x) ≠ 0 := by
    apply Subgroup.relIndex_comap_ne_zero
    rw [Subgroup.relIndex_map_map_of_injective K B (MulAut.conj x).injective]
    exact hind.index_ne_zero
  have eq (g : G) : (((lattice K N g).relIndex (lattice B N g)) : ℂ) *
      density (rats Γ N) (lattice K N g) = density (rats Γ N) (lattice B N g) :=
    @refine_density _ _ _ _ hc _ (inc g) (hk g) (hb g)
  have ev := eq (a*x)
  have rel : (lattice K N (a*x)).relIndex (lattice B N (a*x)) =
      (lattice K N x).relIndex (lattice B N x) := by
    rw [move_lattice h ha,move_lattice h ha,Subgroup.relIndex_map_map_of_injective _ _ (action h ha).injective]
  rw [rel,he,← eq x,mul_left_comm c] at ev
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) ev

end
end ConstantTerm
