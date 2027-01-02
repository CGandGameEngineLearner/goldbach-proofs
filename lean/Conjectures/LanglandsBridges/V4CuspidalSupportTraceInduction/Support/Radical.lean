import Mathlib
import Conjectures.LanglandsBridges.V4InnerSeparableEnvelopeBases
import Conjectures.LanglandsBridges.V4AdelicLevelRadicalAverages
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.MatrixGroup
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Models
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Satake
import Conjectures.LanglandsBridges.V4NilpotentQuotientCuspPeriods

-- From wgyhm, Goldbach 5ab07982a0, Apache-2.0. Relocated support module for this proof.
/-!
Descent and compactness of the unipotent radical. The constant term is a
normalized invariant average, commuting with right translation.
-/

section
/-! Twisted descent for the graded quotients.  The finite sampling
construction of V4AdelicLevelRadicalAverages uses permutation charts.
We instead choose linear functionals defined over the separable closure
whose restrictions to the fixed space take values in the ground field.
They suffice even when the inner action is only a cocycle on the group. -/

namespace DuCT
noncomputable section
open ResearchSupport.Defs.Ramanujan Filter Topology TMA RadA
variable {F I k : Type} [Field F] [Field k] [Fintype I] [DecidableEq I]
variable {w : I → ℤ} {d m : ℕ} {δ : G F → U I (B F)} {σ : G F →* Equiv.Perm I}

def Good (δ : G F → U I (B F)) (σ : G F →* Equiv.Perm I) (l : M I (B F)) :=
  sep F l ∧ ∀ x, fixM δ σ x → ∃ a : F, algebraMap F (B F) a = pl l x

set_option maxHeartbeats 1400000 in
lemma separates (δ : G F → U I (B F)) (σ : G F →* Equiv.Perm I)
    (x : M I (B F)) (hx : ∀ l, Good δ σ l → pl l x = 0) : x = 0 := by
  classical
  obtain ⟨T,hT,ht,hi⟩ := exists_linearIndependent (B F) {x | fixM δ σ x}
  let b : T → M I (B F) := Subtype.val
  have sub : T ⊆ {x | sep F x} := fun _ h => (hT h).1
  obtain ⟨Y,hY,hTY,hy,hj⟩ := exists_linearIndepOn_id_extension hi sub
  let c : Y → M I (B F) := Subtype.val
  change LinearIndependent (B F) c at hj
  let := hj.finite
  let : Fintype Y := Fintype.ofFinite _
  let := hi.finite
  let : Fintype T := Fintype.ofFinite _
  let u := Fintype.linearCombination (B F) c
  have hu : Function.Injective u := linearIndependent_iff_injective_fintypeLinearCombination.mp hj
  obtain ⟨r,he⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  have mem (z : M I (B F)) (hz : sep F z) : z ∈ LinearMap.range u := by
    rw [show LinearMap.range u = _ from Fintype.range_linearCombination (B F) c,
        show Set.range c = Y from Subtype.range_val]
    exact hy hz
  have inv (z : M I (B F)) (hz : sep F z) : u (r z) = z := by
    obtain ⟨b,rfl⟩ := mem z hz
    rw [show r (u b) = b from LinearMap.congr_fun he b]
  have sm (i j : I) : sep F (Matrix.single i j 1) := by
    rw [sreg]
    intro s t
    rw [Matrix.single_apply]
    split
    · exact one_mem _
    · exact zero_mem _
  let l := fun t : Y => Matrix.of fun i j => r (Matrix.single i j 1) t
  have projEq (t : Y) (z) : pl (l t) z = r z t := projs r z t
  have good (t : Y) : Good δ σ (l t) := by
    constructor
    · intro i j
      apply sepcoeff hj (fun v => hY v.property) (c:=r (Matrix.single i j 1)) _ t
      rw [show lin c (r (Matrix.single i j 1)) = _ from inv _ (sm i j)]
      exact sm i j
    intro z hz
    rw [projEq]
    have sp : z ∈ Submodule.span (B F) T := by
      rw [ht]
      exact Submodule.subset_span hz
    rw [←show Set.range b = T from Subtype.range_val] at sp
    obtain ⟨v,ev⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp sp
    have rat : ∀ i, ∃ a : F, algebraMap F (B F) a = v i :=
      EnvB.ratLin (b:=b) hi (fun i => hT i.property) (by rw [show lin b v = z from ev]; exact hz)
    have eq (i : T) : r (b i) = Pi.single (⟨b i,hTY i.property⟩ : Y) 1 := by
      let j : Y := ⟨b i,hTY i.property⟩
      have h : u (Pi.single j 1) = b i := by
        simp only [u,Fintype.linearCombination_apply,Pi.single_apply,ite_smul,zero_smul,one_smul,
          Finset.sum_ite_eq',Finset.mem_univ,ite_true]
        rfl
      exact (congrArg r h.symm).trans (LinearMap.congr_fun he (Pi.single j 1))
    change ∃ a : F, algebraMap F (B F) a = r z t
    rw [←ev,map_sum,Finset.sum_apply]
    choose a ha using rat
    refine ⟨∑ i, if t = (⟨b i,hTY i.property⟩ : Y) then a i else 0,?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [map_smul,Pi.smul_apply,eq,Pi.single_apply,smul_eq_mul,apply_ite (algebraMap F (B F)),
      ha,map_zero,mul_ite,mul_one,mul_zero]
  have xr : x ∈ LinearMap.range u := by
    rw [x.matrix_eq_sum_single]
    exact sum_mem fun i _ => sum_mem fun j _ => by
      simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using
        (LinearMap.range u).smul_mem (x i j) (mem _ (sm i j))
  obtain ⟨z,rfl⟩ := xr
  have rz : z = 0 := by
    funext t
    rw [← show r (u z) = z from LinearMap.congr_fun he z,←projEq]
    exact hx _ (good _)
  rw [rz,map_zero]

end
end DuCT
end

section
/- Adapted from the normalized lifts of V4AdelicLevelRadicalAverages.
Here both the graded coordinates and their descent are twisted. -/
namespace DuCT
noncomputable section
open ResearchSupport.Defs.Ramanujan Filter Topology TMA RadA
variable {F I k : Type} [Field F] [Field k] [Fintype I] [DecidableEq I]
variable {w : I → ℤ} {d m : ℕ} {δ : G F → U I (B F)} {σ : G F →* Equiv.Perm I}

structure Aligned (H : Subgroup (U I (B F))) (w : I → ℤ)
    (δ : G F → U I (B F)) (σ : G F →* Equiv.Perm I) : Prop where
  torus : ∀ u : Fˣ, fixM δ σ (tor w (Units.map (algebraMap F (B F)).toMonoidHom u))
  piece : ∀ x, fixM δ σ x → ∀ m, fixM δ σ (part w m (x-1))
  transfer : ∀ g x, x ∈ H → ∀ d, depth w d x →
    ∃ y ∈ H, y.val = twist g (σ g) (δ g) x.val ∧ depth w d y ∧
      ∀ l, Good δ σ l → ∀ m, pl l (lead w m y) = g (pl l (lead w m x))

structure Chart (δ : G F → U I (B F)) (σ : G F →* Equiv.Perm I) (V : Submodule (B F) (M I (B F))) where
  J : Type
  fin : Fintype J
  l : J → M I (B F)
  hl : ∀ t, Good δ σ (l t)
  inj : ∀ x ∈ V, (∀ t, pl (l t) x = 0) → x = 0
  sur : ∀ c : J → B F, ∃ x ∈ V, ∀ t, pl (l t) x = c t

set_option maxHeartbeats 1200000 in
theorem charts (δ : G F → U I (B F)) (σ : G F →* Equiv.Perm I)
    (V : Submodule (B F) (M I (B F))) : Nonempty (Chart δ σ V) := by
  classical
  let A : Set (Module.Dual (B F) V) := {q | ∃ l, Good δ σ l ∧ (pl l).comp V.subtype = q}
  obtain ⟨T,hs,hsp,hi⟩ := exists_linearIndependent (B F) A
  letI := hi.finite
  letI : Fintype T := Fintype.ofFinite _
  choose l hl he using fun t : T => hs t.property
  let L : V →ₗ[B F] (T → B F) := LinearMap.pi (fun i : T => i.val)
  have step (x : V) (hx : L x = 0) : x = 0 := by
    apply Subtype.ext
    apply DuCT.separates δ σ
    intro y hy
    have st (q : Module.Dual (B F) V) (hq : q ∈ Submodule.span (B F) T) : q x = 0 := by
      induction hq using Submodule.span_induction with
      | mem q h => exact congrFun hx ⟨q,h⟩
      | zero => rfl
      | add a b _ _ ha hb => rw [LinearMap.add_apply,ha,hb,add_zero]
      | smul a b _ hb => rw [LinearMap.smul_apply,hb,smul_zero]
    exact st ((pl y).comp V.subtype) (by rw [hsp];exact Submodule.subset_span ⟨y,hy,rfl⟩)
  have hin : Function.Injective L := (injective_iff_map_eq_zero L).mpr step
  have eq := LinearMap.finrank_le_finrank_of_injective hin
  have le := hi.fintype_card_le_finrank
  rw [Subspace.dual_finrank_eq] at le
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm eq (by rw [Module.finrank_pi]; exact le))).mp hin
  have ll (x : V) (t : T) : pl (l t) x.val = L x t := LinearMap.congr_fun (he t) x
  refine ⟨⟨T,inferInstance,l,hl,?_,?_⟩⟩
  · intro x hx h
    exact congrArg Subtype.val (step ⟨x,hx⟩ (funext fun t => (ll ⟨x,hx⟩ t).symm.trans (h t)))
  · intro c
    obtain ⟨x,hx⟩ := sur c
    exact ⟨x,x.property,fun t => (ll x t).trans (congrFun hx t)⟩
abbrev scF (F : Type) [Field F] := separableClosure F (B F)

section
variable {J : Type} [Fintype J]
theorem Chart.ind {V : Submodule (B F) (M I (B F))} (C : Chart δ σ V)
    {b : J → M I (B F)} (hb : ∀ i, b i ∈ V) (hi : LinearIndependent (B F) b) :
    LinearIndependent (B F) (fun i t => pl (C.l t) (b i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp hi c
  apply C.inj _ (sum_mem fun i _ => V.smul_mem _ (hb i))
  intro t
  simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,map_sum,map_smul] using congrFun hc t
end
variable {S : Set (MvPolynomial (ICv.Z I) ℤ)}
variable {H₀ : Subgroup (U I (B F))}
variable (hs : ∀ g, g ∈ H₀ ↔ ICv.good S g)
variable (p : ℕ) [Fact p.Prime] [CharP F p]
variable {hg₀ : Graded w H₀}

include hs p in
set_option maxHeartbeats 2600000 in
lemma sepLift (hd : 0 < d) (C : Chart δ σ (hg₀.layer d hd))
    (v : C.J → B F) (hv : ∀ i, v i ∈ scF F) :
    ∃ x ∈ H₀, depth w d x ∧ sep F x.val ∧ ∀ i, pl (C.l i) (lead w d x) = v i := by
  classical
  letI := C.fin
  have ini (i : C.J) : ∃ x ∈ H₀, depth w d x ∧ (∀ m, ¬d ∣ m → lead w m x = 0) ∧
      ∀ j, pl (C.l j) (lead w d x) = if i=j then 1 else 0 := by
    obtain ⟨z,⟨x,hx,dx,rfl⟩,hz⟩ := C.sur (fun j => if i=j then 1 else 0)
    obtain ⟨y,hy,dy,ey,py⟩ := allPure hg₀ p d hd x hx dx
    exact ⟨y,hy,dy,py,fun j => by rw [ey,hz]⟩
  choose x hx dx px ex using ini
  have hi : LinearIndependent (B F) (fun i => lead w d (x i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have e := congrArg (pl (C.l j)) hc
    simpa [map_sum,map_smul,ex,mul_ite] using e
  have ev : ∀ᶠ n in atTop, ∀ i, ∀ a b, iterateFrobenius (B F) p n ((x i).val a b) ∈ scF F :=
    eventually_all.mpr fun i => eventually_all.mpr fun a => eventually_all.mpr fun b => sepHigh p _
  obtain ⟨n,hn⟩ := ev.exists
  let f := iterateFrobenius (B F) p n
  let y := fun i => ICv.mp f (x i)
  have hy (i) : y i ∈ H₀ := (hs _).mpr (ICv.go f ((hs _).mp (hx i)))
  have dy (i) : depth w d (y i) := (dx i).mp f
  have sy (i) : sep F (y i).val := (sreg _).mpr (hn i)
  have py (i m) (hm : ¬ d ∣ m) : lead w m (y i) = 0 := by
    rw [show y i = _ from rfl,lead_mp,px _ _ hm,map_zero]
  let b := fun i => lead w d (y i)
  have ib : LinearIndependent (B F) b := by
    have be : b = f.mapMatrix ∘ (fun i => lead w d (x i)) := funext fun i => lead_mp f _ w d
    rw [be]
    exact frob_ind p n _ hi
  have cb := C.ind (b:=b) (fun i => ⟨y i,hy i,dy i,rfl⟩) ib
  obtain ⟨a,sa,ha⟩ := solveSep _ (fun i j => spl (C.hl j).1 (spart (sdif (sy i)) w d)) cb v hv
  obtain ⟨z,hz,dz,sz,ez⟩ := sep_sum hd (fun i => a i • b i)
    (fun i => powerSep hg₀ (hy i) (dy i) hd (py i) (sy i) (sa i))
  refine ⟨z,hz,dz,sz,fun i => ?_⟩
  rw [ez,map_sum]
  simpa only [map_smul,smul_eq_mul,b,lead] using ha i
section
variable (C : ∀ m, (hm : 0 < m) → Chart δ σ (hg₀.layer m hm))
  {x y : U I (B F)}
def normed (d : ℕ) (x : U I (B F)) :=
  ∀ m (hm : 0 < m), d < m → ∀ j, pl ((C m hm).l j) (lead w m x) = 0

include hs p in
lemma normalize (hd : 0 < d) (v : (C d hd).J → B F) (hv : ∀ i, v i ∈ scF F) :
    ∃ x ∈ H₀, depth w d x ∧ sep F x.val ∧
      (∀ i, pl ((C d hd).l i) (lead w d x) = v i) ∧ normed C d x := by
  have stage (a : ℕ) : ∃ x ∈ H₀, depth w d x ∧ sep F x.val ∧
      (∀ i, pl ((C d hd).l i) (lead w d x) = v i) ∧
      ∀ m (hm : 0 < m), d < m → m < a → ∀ i, pl ((C m hm).l i) (lead w m x) = 0 := by
    induction a with
    | zero =>
      obtain ⟨x,hx,dx,sx,e⟩ := sepLift hs p hd (C d hd) v hv
      exact ⟨x,hx,dx,sx,e,fun _ _ _ h => by omega⟩
    | succ a ih =>
      obtain ⟨x,hx,dx,sx,e,h⟩ := ih
      by_cases ha : d < a
      · have pe := hd.trans ha
        let u := fun i => -pl ((C a pe).l i) (lead w a x)
        have su : ∀ i, u i ∈ scF F := fun i =>
          neg_mem (spl ((C a pe).hl i).1 (spart (sdif sx) w a))
        obtain ⟨y,hy,dy,sy,ey⟩ := sepLift hs p pe (C a pe) u su
        have low (m) (hm : m < a) : lead w m (x*y) = lead w m x := by
          rw [lead_mul dx dy (by omega),dy.part hm,add_zero]
        refine ⟨_,H₀.mul_mem hx hy,dx.mul (dy.mono ha.le),sprod sx sy,
          fun i => by rw [low d ha,e],?_⟩
        intro m hm ht hma i
        by_cases em : m = a
        · subst m
          rw [lead_mul dx dy (by omega),map_add,ey]
          exact add_neg_cancel _
        · rw [low m (by omega),h _ _ ht (by omega)]
      · exact ⟨x,hx,dx,sx,e,fun _ _ ht h' => by omega⟩
  obtain ⟨x,hx,dx,sx,e,h⟩ := stage (bound w+1)
  refine ⟨_,hx,dx,sx,e,fun m hm ht i => ?_⟩
  by_cases ha : bound w < m
  · rw [high w m ha,map_zero]
  · exact h _ _ ht (by omega) i

lemma normed.unique (hd : 0 < d) (hx : x ∈ H₀) (hy : y ∈ H₀)
    (dx : depth w d x) (dy : depth w d y)
    (nx : normed C d x) (ny : normed C d y)
    (he : ∀ i, pl ((C d hd).l i) (lead w d x) = pl ((C d hd).l i) (lead w d y)) :
    x = y := by
  have st (m : ℕ) (h : d ≤ m) : depth w m (x*y⁻¹) := by
    induction m,h using Nat.le_induction with
    | base => exact dx.mul (dy.inv hd)
    | succ m hm ih =>
      have hp := hd.trans_le hm
      apply ih.next
      apply (C m hp).inj _ ⟨_,H₀.mul_mem hx (H₀.inv_mem hy),ih,rfl⟩
      intro i
      have eq : lead w m (x*y⁻¹) + lead w m y = lead w m x := by
        rw [←lead_mul ih dy (by omega),inv_mul_cancel_right]
      rw [eq_sub_of_add_eq eq,map_sub,sub_eq_zero]
      rcases hm.eq_or_lt with rfl|ht
      · exact he _
      · rw [nx _ _ ht,ny _ _ ht]
  exact mul_inv_eq_one.mp ((st (bound w+d+1) (by omega)).finish (by omega))

include p in
lemma normed.supp (hd : 0 < d) (hx : x ∈ H₀) (dx : depth w d x) (nx : normed C d x) :
    ∀ m, ¬ d ∣ m → lead w m x = 0 := by
  apply tidySupp hg₀ p hx dx hd (fun a ha => allPure hg₀ p _ (hd.trans ha))
  intro m hm y hy dy ey
  have ht := hd.trans hm
  exact (C m ht).inj _ ⟨y,hy,dy,ey⟩ (nx m ht hm)
end

variable (hD : Aligned H₀ w δ σ)
variable (C : ∀ m, (hm : 0 < m) → Chart δ σ (hg₀.layer m hm))
include hD hs p in
theorem rationalLift (hd : 0 < d) (v : (C d hd).J → F) :
    ∃ x ∈ H₀, depth w d x ∧ fixM δ σ x.val ∧
        (∀ i, pl ((C d hd).l i) (lead w d x) = algebraMap F (B F) (v i)) ∧
        (∀ m, ¬ d ∣ m → lead w m x = 0) ∧ normed C d x := by
  obtain ⟨x,hx,dx,sx,ex,nx⟩ := normalize hs p C hd (fun i => algebraMap F (B F) (v i))
    (fun i => (scF F).algebraMap_mem _)
  refine ⟨_,hx,dx,⟨sx,?_⟩,ex,normed.supp p C hd hx dx nx,nx⟩
  intro g

  obtain ⟨y,hy,ey,dy,step⟩ := hD.transfer g x hx d dx
  have epl (m) (hm : 0 < m) (i) : pl ((C m hm).l i) (lead w m y) =
      g (pl ((C m hm).l i) (lead w m x)) :=
    step _ ((C m hm).hl i) m
  have ny : normed C d y := by
    intro m hm h i
    rw [epl,nx m hm h,map_zero]
  have eq : x = y := normed.unique C hd hx hy dx dy nx ny (by
    intro i
    rw [epl,ex,AlgEquiv.commutes])

  subst y
  exact ey.symm

include hs in
set_option maxHeartbeats 1700000 in
lemma extendInj {E' : Type} [Field E'] (e : B F →+* E') (hd : 0 < d)
    (U : Chart δ σ (hg₀.layer d hd)) (x : ICv.G I E') (hx : ICv.good S x) (dx : depth w d x)
    (hz : ∀ i, pl (e.mapMatrix (U.l i)) (lead w d x) = 0) : depth w (d+1) x := by
  classical
  apply dx.next
  ext i j
  by_contra h
  have ne : lead w d x i j ≠ 0 := h
  letI := e.toAlgebra
  let D := insert (lead w d x i j)⁻¹ (Set.range (ICv.coord x))
  let A := Algebra.adjoin (B F) D
  haveI : Algebra.FiniteType (B F) A := Algebra.FiniteType.adjoin_of_finite
    ((Set.finite_range _).insert _)
  let a := A.val.toRingHom
  have ai : Function.Injective a := Subtype.val_injective
  obtain ⟨y,hy⟩ := ICv.lift A x (fun t => Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_range_self t)))
  have cy : ICv.good S y := fun f hf => ai (by rw [ICv.evmap,hy,hx _ hf,map_zero])
  obtain ⟨q⟩ := spPoint (B F) A
  let b := q.toRingHom
  have gy := (hs _).mpr (ICv.go b cy)
  have dy : depth w d (ICv.mp b y) := by
    intro i j h
    have l : dd y i j = 0 := ai (by rw [ddmap,show ICv.mp a y = x from hy,map_zero];exact dx i j h)
    change dd (ICv.mp b y) i j = 0
    rw [←ddmap,l,map_zero]
  have he : lead w d (ICv.mp b y) = 0 := by
    refine U.inj _ ⟨_,gy,dy,rfl⟩ ?_
    intro t
    let l := (algebraMap (B F) A).mapMatrix (U.l t)
    have l' : a.mapMatrix l = e.mapMatrix (U.l t) := rfl
    have l'' : b.mapMatrix l = U.l t := Matrix.ext fun i j => q.commutes (U.l t i j)
    have z : evl l w d y = 0 := ai (by
      rw [evlmap,show ICv.mp a y = x from hy,l',map_zero];exact hz t)
    change evl (U.l t) w d (ICv.mp b y) = 0
    rw [←l'',←evlmap,z,map_zero]
  let r : A := ⟨_,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have u : ll w d y i j * r = 1 := ai (by
    rw [map_mul,llmap,show ICv.mp a y = x from hy,map_one];exact mul_inv_cancel₀ ne)
  have b' : ll w d (ICv.mp b y) i j = 0 := congrArg (fun z : M I (B F) => z i j) he
  have z := congrArg b u
  rw [map_mul,llmap,b',zero_mul,map_one] at z
  exact zero_ne_one z

end
end DuCT
end

section
namespace DuCT
noncomputable section
open ResearchSupport.Defs.Ramanujan Filter Topology TMA RadA
variable {F I k : Type} [Field F] [Field k] [Fintype I] [DecidableEq I]
variable {w : I → ℤ} {d m : ℕ} {δ : G F → U I (B F)} {σ : G F →* Equiv.Perm I}

variable {H : Subgroup (U I (B F))}

def full (w : I → ℤ) (δ : G F → U I (B F)) (σ : G F →* Equiv.Perm I) : Prop :=
  ∀ u : Fˣ, fixM δ σ (tor w (Units.map (algebraMap F (B F)).toMonoidHom u))

theorem full.weights [Infinite F] (h : full w δ σ) (g : G F) :
    (∀ i j, (δ g).val i j ≠ 0 → w i = w ((σ g)⁻¹ j)) ∧
    (∀ i j, (δ g).inv i j ≠ 0 → w ((σ g)⁻¹ i) = w j) := by
  let z (t : Fˣ) := Units.map (algebraMap F (B F)).toMonoidHom t
  let w' := fun i => w ((σ g)⁻¹ i)
  have eq (t : Fˣ) :
      (δ g).val * tor w' (z t) * (δ g).inv = tor w (z t) := by
    have e := (h t).2 g
    rw [twist_eq, ←torMap] at e
    have h' : Matrix.of (fun i j => g ((algebraMap F (B F)).mapMatrix (tor w t)
        ((σ g)⁻¹ i) ((σ g)⁻¹ j))) = tor w' (z t) := by
      change _ = tor w' (Units.map (algebraMap F (B F)).toMonoidHom t)
      rw [←torMap]
      ext i j
      simp only [Matrix.of_apply,RingHom.mapMatrix_apply,Matrix.map_apply,AlgEquiv.commutes,
        tor,Matrix.diagonal_apply,EmbeddingLike.apply_eq_iff_eq,w']
    rw [h',torMap] at e
    exact e
  constructor
  · intro i j hn
    apply LiuWeyl.WY.zpow_eq_ext (k:=F)
    intro t
    have e := congrArg (fun a => (a * (δ g).val) i j) (eq t)
    rw [Matrix.mul_assoc,Units.inv_val,Matrix.mul_one,tor,tor,Matrix.mul_diagonal,
      Matrix.diagonal_mul,mul_comm] at e
    apply (algebraMap F (B F)).injective
    simpa only [z,w',←map_zpow,Units.coe_map] using! mul_right_cancel₀ hn e.symm
  · intro i j hn
    apply LiuWeyl.WY.zpow_eq_ext (k:=F)
    intro t
    have e := congrArg (fun a => ((δ g).inv * a) i j) (eq t)
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,Units.inv_val,Matrix.one_mul,tor,tor,
      Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm] at e
    apply (algebraMap F (B F)).injective
    simpa only [z,w',←map_zpow,Units.coe_map] using! mul_left_cancel₀ hn e

def mask (w : I → ℤ) (P : ℤ → Prop) [DecidablePred P] (x : M I k) : M I k :=
  Matrix.of fun i j => if P (w i-w j) then x i j else 0

lemma full.mask_eq [Infinite F] (h : full w δ σ) (g : G F)
    (P : ℤ → Prop) [DecidablePred P] (x : M I (B F)) :
    twist g (σ g) (δ g) (mask w P x) = mask w P (twist g (σ g) (δ g) x) := by
  ext i j
  simp only [twist_eq,mask,Matrix.of_apply,Matrix.mul_apply,Finset.sum_mul]
  have sumif (f : I → B F) : (∑ k, if P (w i-w j) then f k else 0) =
      if P (w i-w j) then ∑ k, f k else 0 := by
    by_cases e : P (w i-w j) <;> simp [e]
  rw [←sumif]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [←sumif]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hb : (δ g).inv b j = 0
  · simp [hb]
  by_cases ha : (δ g).val i a = 0
  · simp [ha]
  have e : w ((σ g)⁻¹ a) - w ((σ g)⁻¹ b) = w i - w j := by
    rw [←(h.weights g).1 _ _ ha,(h.weights g).2 _ _ hb]
  rw [e]
  split <;> simp

lemma full.part_eq [Infinite F] (h : full w δ σ) (g : G F)
    (m : ℕ) (x : M I (B F)) :
    twist g (σ g) (δ g) (part w m x) = part w m (twist g (σ g) (δ g) x) :=
  h.mask_eq g (fun x => x = (m:ℤ)) x

lemma full.fixPart [Infinite F] (h : full w δ σ) (m : ℕ)
    {x : M I (B F)} (hx : fixM δ σ x) : fixM δ σ (part w m x) :=
  ⟨spart hx.1 _ _,fun g => by rw [h.part_eq,hx.2]⟩

lemma full.dep [Infinite F] (h : full w δ σ) (g : G F)
    {x y : U I (B F)} (eq : y.val = twist g (σ g) (δ g) x.val)
    (hx : depth w d x) : depth w d y := by
  have e : mask w (fun z => z < (d:ℤ)) (dif x) = 0 := by
    ext i j
    simp only [mask,Matrix.of_apply,Matrix.zero_apply]
    split
    · exact hx _ _ ‹_›
    · rfl
  have t := h.mask_eq g (fun z => z < (d:ℤ)) (dif x)
  rw [e,map_zero,dif,map_sub,map_one,←eq] at t
  intro i j hij
  simpa only [mask,Matrix.of_apply,hij,ite_true,Matrix.zero_apply,dif] using
    congrArg (fun a => a i j) t.symm

lemma full.read [Infinite F] (h : full w δ σ) (g : G F) (m : ℕ)
    {l : M I (B F)} (hl : Good δ σ l)
    {x : M I (B F)} (hx : x ∈ Submodule.span (B F) {z | fixM δ σ z}) :
    pl l (part w m (twist g (σ g) (δ g) x)) = g (pl l (part w m x)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    change fixM δ σ x at hx
    obtain ⟨a,ha⟩ := hl.2 _ (h.fixPart m hx)
    rw [hx.2,←ha,g.commutes]
  | zero => simp [part,show Matrix.of (fun _ _ : I => (0 : B F)) = 0 from rfl]
  | add x y _ _ hx hy =>
    rw [map_add,part_add,part_add,map_add,map_add,map_add,hx,hy]
  | smul a x hx he =>
    have es (c : B F) (z : M I (B F)) : part w m (c • z) = c • part w m z := by
      ext i j
      simp [part,mul_ite]
    rw [tw_smul,es,es,map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_mul,he]

theorem aligned [Infinite F] (h : full w δ σ)
    (hG : ∀ g x, x ∈ H → ∃ y ∈ H, y.val = twist g (σ g) (δ g) x.val)
    (hsp : ∀ x ∈ H, x.val ∈ Submodule.span (B F) {z | fixM δ σ z}) :
    Aligned H w δ σ := by
  refine ⟨h,fun x hx m => h.fixPart m (fsub _ _ hx (fone _ _)),?_⟩
  intro g x hx d dx
  obtain ⟨y,hy,ey⟩ := hG g x hx
  refine ⟨_,hy,ey,h.dep g ey dx,fun l hl m => ?_⟩
  have hs : dif x ∈ Submodule.span (B F) {z | fixM δ σ z} :=
    sub_mem (hsp x hx) (Submodule.subset_span (fone _ _))
  have e : dif y = twist g (σ g) (δ g) (dif x) := by rw [dif,dif,map_sub,map_one,ey]
  rw [lead,e]
  exact h.read g m hl hs

end
end DuCT
end

section
/- The approximation argument for twisted forms, following
V4AdelicLevelRadicalAverages. Every local group is written in the basis
in which the contracting cocharacter is diagonal. -/
namespace DuCT
noncomputable section
open ResearchSupport.Defs.Ramanujan Filter Topology TMA RadA
variable {F I k : Type} [Field F] [Field k] [Fintype I] [DecidableEq I]
variable {w : I → ℤ} {d m : ℕ} {δ : G F → U I (B F)} {σ : G F →* Equiv.Perm I}
variable {S : Set (MvPolynomial (ICv.Z I) ℤ)}
variable {H₀ : Subgroup (U I (B F))}
variable (hs : ∀ g, g ∈ H₀ ↔ ICv.good S g)
variable (p : ℕ) [Fact p.Prime] [CharP F p]
variable {hg₀ : Graded w H₀}

variable (hD : Aligned H₀ w δ σ)
variable (C : ∀ m, (hm : 0 < m) → Chart δ σ (hg₀.layer m hm))
section
variable (V : Place F → ValuationSubring (B F))
variable (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val)
variable (K : Type) [Field K] [Finite K] [Algebra (RatFunc K) F] [FunctionField K F]
open Classical in
def fullBd (s : Place F → F) :=
  ∀ d (hd : 0 < d), d ≤ bound w →
    ∀ i : (C d hd).J, ∃ x ∈ H₀, depth w d x ∧ fixM δ σ x.val ∧
      (∀ j, pl ((C d hd).l j) (lead w d x) = if i=j then 1 else 0) ∧
      (∀ m, ¬ d ∣ m → lead w m x = 0) ∧ normed C d x ∧ matrixBd V s (dif x)

include hv K p hD hs in
lemma common :
    ∃ u, damp V u ∧ adjusts V u ∧ fullBd C V u := by
  classical
  let P := fun (d : Fin (bound w+1)) (s : Place F → F) =>
    ∀ hd : 0 < d.val, ∀ i : (C d.val hd).J, ∃ x ∈ H₀, depth w d.val x ∧ fixM δ σ x.val ∧
      (∀ j, pl ((C d.val hd).l j) (lead w d.val x) = if i=j then 1 else 0) ∧
      (∀ m, ¬ d.val ∣ m → lead w m x = 0) ∧ normed C d.val x ∧ matrixBd V s (dif x)
  have e (d) : ∃ s, damp V s ∧ P d s := by
    by_cases hd : 0 < d.val
    · letI := (C d.val hd).fin
      choose x hx dx ex tx px nx using fun i : (C d.val hd).J =>
        rationalLift hs p hD C hd (fun j => if i=j then 1 else 0)
      obtain ⟨u,hu,he⟩ := matricesBd V hv K (fun i => dif (x i))
      refine ⟨u,hu,fun _ i => ⟨_,hx i,dx i,ex i,?_,px i,nx i,he i⟩⟩
      intro j
      simp [tx, apply_ite (algebraMap F (B F))]
    · exact ⟨1,damp.unit _,fun h => (hd h).elim⟩
  obtain ⟨s,hs',he⟩ := joinBd P e (by
    intro d u s ha h hd i
    obtain ⟨x,hx,dx,sx,ex,px,nx,tx⟩ := h hd i
    exact ⟨x,hx,dx,sx,ex,px,nx,fun j k => (tx j k).mul ha⟩)
  obtain ⟨a,ha,hb⟩ := additive V hv K
  refine ⟨s*a,hs'.mul ha,hb.mul V hs',?_⟩
  rw [mul_comm]
  intro d hd h i
  obtain ⟨x,hx,dx,sx,ex,px,nx,tx⟩ := he ⟨d,by omega⟩ hd i
  exact ⟨x,hx,dx,sx,ex,px,nx,fun j k => (tx j k).mul ha⟩
end

section
variable {V : Place F → ValuationSubring (B F)} {s : Place F → F}
variable (hs' : damp V s) (hb : fullBd C V s)
variable (v : Place F) (M₀ : Subgroup (U I (E (V v))))
variable (he : ∀ x ∈ H₀, fixM δ σ x.val → ICv.mp (coeV (V v)) x ∈ M₀)
variable (hk : IsCompact (cut M₀ (O (V v)) : Set M₀))

include hD hs p he hs' hb hk in
set_option maxHeartbeats 2300000 in
theorem localLift (hd : 0 < d) (hl : d ≤ bound w)
    (u : M₀) (hu : u.val.val = tor w ((uval hs' v)^2))
    (a : (C d hd).J → E (V v)) (ha : ∀ i, a i ∈ closure (Set.range (emb (V v))))
    (hb' : ∀ i, emb (V v) (s v)*a i ∈ O (V v)) :
    ∃ x ∈ dzone M₀ w d u (cut M₀ (O (V v))),
      coords (dl (V v) (C d hd).l) w d x.val = a := by
  classical
  letI := (C d hd).fin
  let D := dzone M₀ w d u (cut M₀ (O (V v)))
  let L := dl (V v) (C d hd).l
  let f := fun x : M₀ => coords L w d x.val
  let R := E (V v)
  let e := emb (V v)
  let g := coeV (V v)
  have cf : Continuous f := (continuousCoords L w d).comp continuous_subtype_val
  have cD : IsClosed (f '' D) := ((compactZone M₀ w d u _ hk).image cf).isClosed
  let atI := fun (i : (C d hd).J) (r : R) j => if i=j then r else 0
  have total : a = ∑ i, atI i (a i) := by
    funext j
    simp [atI,Finset.sum_apply]
  rw [total]
  apply dzSum L hd
  intro i
  change atI i (a i) ∈ f '' D
  have ci : Continuous (atI i) := continuous_pi fun j => by
    by_cases h : i=j
    · simp only [atI,h,if_true];exact continuous_id
    · simpa [atI,h] using (continuous_const (X:=R) (y:=(0:R)))
  let W := {z : R | e (s v)*z ∈ O (V v)}
  have op : IsOpen W := (Valued.isOpen_valuationSubring _).preimage (continuous_const.mul continuous_id)
  refine closure_minimal (s:=W ∩ Set.range e) (t:=atI i ⁻¹' (f '' D)) ?_
    (cD.preimage ci) (op.inter_closure ⟨hb' i,ha i⟩)
  rintro _ ⟨hr,r,rfl⟩
  obtain ⟨x,hx,dx,sx,ex,px,nx,bx⟩ := hb d hd hl i
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (B F) r) hd
  obtain ⟨y,hy,dy,ey⟩ := hg₀.dilate hx dx hd t
  have ny : normed C d y := by
    intro m hm hm' j
    rw [ey,map_smul,nx _ _ hm',smul_zero]
  let z := fun j : (C d hd).J => if i=j then r else 0
  have py (j) : pl ((C d hd).l j) (lead w d y) = algebraMap F (B F) (z j) := by
    rw [ey,ht,map_smul,ex]
    simp [z,apply_ite (algebraMap F (B F))]
  obtain ⟨y',hy',dy',sy',ey',_,ny'⟩ := rationalLift hs p hD C hd z
  have eq := normed.unique C hd hy hy' dy dy' ny ny' (fun j => (py j).trans (ey' j).symm)
  have sy : fixM δ σ y.val := eq.symm ▸ sy'
  let yy : M₀ := ⟨ICv.mp g y,he _ hy sy⟩
  refine ⟨yy,⟨?_,dy.mp g⟩,?_⟩
  · letI := CharP.of_ringHom_of_ne_zero e p (Fact.out : p.Prime).ne_zero
    have tu : depth w 1 (u.val*ICv.mp g y*u.val⁻¹) := by
      intro l j h
      rw [twistDeg hu,(dy.mp g).mono hd l j h,mul_zero]
    exact pairInt p tu (scaled g u.val hu hd dy ey px (hs'.1 v).2 (by rw [ht];exact hr)
      fun l j => bx l j v)
  funext j
  change pl (g.mapMatrix ((C d hd).l j)) (lead w d (ICv.mp g y)) = atI i (e r) j
  rw [lead_mp,pl_eq,←proj_mp,←pl_eq,py]
  unfold atI z
  split
  · rfl
  · rw [map_zero,map_zero]
end
section
variable {V : Place F → ValuationSubring (B F)}
variable {M₀ : ∀ v, Subgroup (U I (E (V v)))}
def localOK (δ : G F → U I (B F)) (σ : G F →* Equiv.Perm I) (S : Set (MvPolynomial (ICv.Z I) ℤ))
    (V : Place F → ValuationSubring (B F))
    (H : ∀ v, Subgroup (U I (E (V v)))) :=
  ∀ v, ∀ x, x ∈ H v ↔ ICv.good S x ∧ x.val ∈ closure (source δ σ (coeV (V v)))

variable (hl : localOK δ σ S V M₀)
include hl hs in
lemma inH (v) (x : U I (B F)) (hx : x ∈ H₀) (h : fixM δ σ x.val) :
    ICv.mp (coeV (V v)) x ∈ M₀ v :=
  (hl v _).mpr ⟨ICv.go _ ((hs x).mp hx),subset_closure ⟨_,h,rfl⟩⟩

variable (K : Type) [Field K] [Finite K] [Algebra (RatFunc K) F] [FunctionField K F]
variable (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val)
include hv K hD hl in
lemma coordsBase (d : ℕ) (x : A V M₀) {l : M I (B F)} (h : Good δ σ l) :
    base V (fun v => pl ((coeV (V v)).mapMatrix l) (lead w d (x v).val)) := by
  constructor
  · intro v
    let f := coeV (V v)
    let q := fun m : M I (E (V v)) => pl (f.mapMatrix l) (part w d (m-1))
    have cq : Continuous q := (TMA.pc _).comp ((continuousPart w d).comp
      (continuous_id.sub continuous_const))
    have e : (x v).val.val ∈ closure (source δ σ f) :=
      ((hl v _).mp (x v).property).2
    apply closure_minimal (t:=q ⁻¹' closure (Set.range (emb (V v)))) _ (isClosed_closure.preimage cq) e
    rintro _ ⟨b,hb,rfl⟩
    obtain ⟨r,hr⟩ := h.2 _ (hD.piece _ hb d)
    apply subset_closure
    refine ⟨r,?_⟩
    change f (algebraMap F (B F) r) = _
    rw [hr,pl_eq,proj_mp,partMap,map_sub,map_one]
    rfl
  filter_upwards [eReg K V hv l,x.property] with v h₁ h₂
  have hi : intPair (O (V v)) (x v).val := h₂
  apply rproj h₁
  intro i j
  simp only [lead,part,Matrix.of_apply]
  split
  · exact rsub hi.1 (rone _) i j
  · exact zero_mem _
end

section
variable (V : Place F → ValuationSubring (B F)) (M₀ : ∀ v, Subgroup (U I (E (V v))))
def ratSG (δ : G F → U I (B F)) (σ : G F →* Equiv.Perm I) : Subgroup (A V M₀) := by
  let U : Set (A V M₀) := {x | ∃ m, fixM δ σ m ∧
    ∀ v, (x v).val.val = (coeV (V v)).mapMatrix m}
  refine ⟨⟨⟨U,?_⟩,?_⟩,?_⟩
  · rintro x y ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    exact ⟨a*b,fmul _ _ ha hb,fun v => by
      change (x v).val.val * (y v).val.val = _
      rw [ea,eb,map_mul]⟩
  · exact ⟨1,fone _ _,fun _ => (map_one _).symm⟩
  · rintro x ⟨a,ha,ea⟩
    have h (v) : ((coeV (V v)).mapMatrix a).det ≠ 0 := by
      rw [←ea]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp (x v).val.isUnit).ne_zero
    rcases isEmpty_or_nonempty (Place F) with h'|⟨v⟩
    · exact ⟨1,fone _ _,fun v => isEmptyElim v⟩
    refine ⟨a⁻¹,finv _ _ ha (minv _ _ (h (Classical.choice v))).1,fun t => ?_⟩
    rw [← (minv _ _ (h t)).2,←ea]
    exact (Matrix.inv_eq_right_inv (x t).val.val_inv).symm

end
section
variable {V : Place F → ValuationSubring (B F)} {M₀ : ∀ v, Subgroup (U I (E (V v)))}
variable (K : Type) [Field K] [Finite K] [Algebra (RatFunc K) F] [FunctionField K F]
variable (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val)
variable (hl : localOK δ σ S V M₀)
variable (ht : ∀ t : (B F)ˣ, ∃ y∈H₀, y.val = tor w t)
variable {s : Place F → F} (hs' : damp V s)

include hl hv K hs in
theorem globalPoint {x : U I (B F)} (hx : x ∈ H₀) (h : fixM δ σ x.val) :
    ∃ y ∈ ratSG V M₀ δ σ, ∀ v, valAt V M₀ v y = ICv.mp (coeV (V v)) x := by
  let z : ∀ v, M₀ v := fun v => ⟨_,inH hs hl v x hx h⟩
  have hz : ∀ᶠ v in cofinite, z v ∈ Kloc V M₀ v := by
    filter_upwards [eReg K V hv x.val,eReg K V hv x.inv] with v a b
    exact ⟨a,b⟩
  exact ⟨⟨z,hz⟩,⟨x.val,h,fun v => rfl⟩,fun v => rfl⟩

include hl hD ht hs hs' in
theorem uniformizer :
    ∃ u : A V M₀, (∀ v, (u v).val.val = tor w ((uval hs' v)^2)) ∧
      ∀ᶠ v in cofinite, u v = 1 := by
  let f := algebraMap F (B F)
  let s' := fun v => Units.mk0 (s v) (hs'.1 v).1
  choose y hy ey using fun v => ht (Units.map f.toMonoidHom (s' v ^ 2))
  have hd (v) : fixM δ σ (y v).val := by rw [ey];exact hD.torus _
  let u : ∀ v, M₀ v := fun v => ⟨_,inH hs hl v _ (hy v) (hd v)⟩
  have e (v) : (u v).val.val = tor w (uval hs' v ^ 2) := by
    let a := coeV (V v)
    change a.mapMatrix (y v).val = _
    rw [ey,torMap,map_pow,map_pow,show Units.map a.toMonoidHom (Units.map f.toMonoidHom (s' v)) = uval hs' v by apply Units.ext; rfl]
  have eu : ∀ᶠ v in cofinite, u v = 1 := by
    filter_upwards [hs'.2] with v ev
    apply Subtype.ext
    apply Units.ext
    have uv : uval hs' v = 1 := Units.ext (show emb (V v) (s v) = 1 by rw [ev,map_one])
    rw [e,uv]
    simp [tor,Matrix.diagonal_one]
  exact ⟨⟨u,eu.mono (fun v h => h.symm ▸ (Kloc V M₀ v).one_mem)⟩,e,eu⟩
variable (hb : fullBd C V s) (ha : adjusts V s) (hk : ∀ v, IsCompact (Kloc V M₀ v : Set (M₀ v)))

include K hv hl hs p hD hs' hb ha hk in
set_option maxHeartbeats 2000000 in
lemma nextStep (u : A V M₀) (hu : ∀ v, (u v).val.val = tor w (uval hs' v ^ 2))
    (eu : ∀ᶠ v in cofinite, u v = 1)
    (d : ℕ) (le : d < bound w) (x : A V M₀) (hx : x ∈ filt V M₀ w d) :
    ∃ r ∈ ratSG V M₀ δ σ, r ∈ filt V M₀ w d ∧ ∃ z ∈ wrap V M₀ w u, z ∈ filt V M₀ w d ∧
      r⁻¹*x*z⁻¹ ∈ filt V M₀ w (d+1) := by
  classical
  let D := C (d+1) (Nat.succ_pos d)
  let l := fun v => dl (V v) D.l
  let y := fun i v => pl (l v i) (lead w (d+1) (x v).val)
  have yi (i) : base V (y i) := coordsBase hD hl K hv (d+1) x (D.hl i)
  choose a ea using fun i => ha (y i) (yi i)
  let b := fun v i => y i v - emb (V v) (a i)
  have eb (v i) : b v i ∈ closure (Set.range (emb (V v))) := by
    let f := fun z => z - emb (V v) (a i)
    have h : Continuous f := continuous_id.sub continuous_const
    refine closure_minimal (s:=Set.range (emb (V v))) (t:=f ⁻¹' closure (Set.range (emb (V v))))
      ?_ (isClosed_closure.preimage h) ((yi i).1 v)
    rintro _ ⟨r,rfl⟩
    exact subset_closure ⟨r-a i,map_sub _ _ _⟩
  obtain ⟨g,hg,dg,sg,eg,_⟩ := rationalLift hs p hD C (Nat.succ_pos d) a
  obtain ⟨r,hr,er⟩ := globalPoint hs K hv hl hg sg
  have dr (v) : depth w (d+1) (valAt V M₀ v r) := by rw [er];exact dg.mp _
  choose z hz ez using fun v => localLift hs p hD C hs' hb v _ (inH hs hl v) (hk v)
    (Nat.succ_pos d) le (u v) (hu v) (b v) (eb v) (fun i => ea i v)
  have ze : ∀ᶠ v in cofinite, z v ∈ Kloc V M₀ v := by
    filter_upwards [eu] with v hv
    simpa only [hv,one_mul,inv_one,mul_one] using (hz v).1
  let Z : A V M₀ := ⟨z,ze⟩
  have dz (v) : depth w (d+1) (valAt V M₀ v Z) := (hz v).2
  have dx (v) : depth w (d+1) (valAt V M₀ v x) := hx v
  have Zm : Z ∈ wrap V M₀ w u :=
    ⟨fun v => (hz v).1,fun v => (dz v).mono (by omega)⟩
  refine ⟨r,hr,dr,Z,Zm,dz,?_⟩
  intro v
  have good : ICv.good S (valAt V M₀ v (r⁻¹*x*Z⁻¹)) :=
    ((hl v _).mp ((r⁻¹*x*Z⁻¹) v).property).1
  apply extendInj hs (coeV (V v)) (Nat.succ_pos d) D _ good
  · rw [map_mul,map_mul,map_inv,map_inv]
    exact (((dr v).inv (by omega)).mul (dx v)).mul ((dz v).inv (by omega))
  intro i
  let f := pl (l v i)
  have rr : f (lead w (d+1) (valAt V M₀ v r)) = emb (V v) (a i) := by
    change pl ((coeV (V v)).mapMatrix (D.l i)) _ = _
    rw [er,lead_mp,pl_eq,←proj_mp,←pl_eq]
    exact congrArg (coeV (V v)) (eg i)
  have zz : f (lead w (d+1) (valAt V M₀ v Z)) =
      f (lead w (d+1) (valAt V M₀ v x)) - emb (V v) (a i) := congrFun (ez v) i
  change f _ = _
  have pos := Nat.succ_pos d
  rw [map_mul,map_mul,map_inv,map_inv,lead_mul (((dr v).inv pos).mul (dx v)) ((dz v).inv pos)
    (by omega),lead_mul ((dr v).inv pos) (dx v) (by omega),lead_inv (dr v) pos,lead_inv (dz v) pos,
    map_add,map_add,map_neg,map_neg,rr,zz]
  abel

include hs hD p K hv hl ht hk in
set_option maxHeartbeats 2400000 in
theorem factorAll [IsTopologicalGroup (A V M₀)] :
    ∃ L : Subgroup (A V M₀), IsCompact (L : Set (A V M₀)) ∧ L ≤ filt V M₀ w 0 ∧
      ∀ d y, y ∈ filt V M₀ w d → ∃ r ∈ ratSG V M₀ δ σ, r ∈ filt V M₀ w d ∧
        ∃ z ∈ L, z ∈ filt V M₀ w d ∧ y = r*z := by
  classical
  let hg := graded ht
  let c := fun m hm => Classical.choice (charts δ σ (hg.layer m hm))
  obtain ⟨s,hs',ha,hb⟩ := common hs p hD c V hv K
  obtain ⟨u,hu,eu⟩ := uniformizer hs hD hl ht hs'
  let D := filt V M₀ w
  let R := ratSG V M₀ δ σ
  let L := wrap V M₀ w u
  refine ⟨L,wrapCp _ _ _ _ hk,inf_le_right,fun d => ?_⟩
  suffices ∀ m : ℕ, bound w ≤ d+m → ∀ y ∈ D d, ∃ r ∈ R, r ∈ D d ∧
        ∃ z ∈ L, z ∈ D d ∧ y = r*z from this (bound w) (by omega)
  intro m
  induction m generalizing d with
  | zero =>
    intro h y hy
    exact ⟨1,R.one_mem,(D d).one_mem,1,L.one_mem,(D d).one_mem,by
      rw [atEnd (by simpa using h) y hy,one_mul]⟩
  | succ m ih =>
    intro h y hy
    by_cases hd : bound w ≤ d
    · exact ih d (by omega) y hy
    obtain ⟨r,hr,dr,z,hz,dz,h1⟩ :=
      nextStep hs p hD c K hv hl hs' hb ha hk u hu eu d (by omega) y hy
    obtain ⟨a,ra,da,b,lb,db,e⟩ := ih (d+1) (by omega) _ h1
    have le : D (d+1) ≤ D d := filtr (Nat.le_succ d)
    refine ⟨r*a,R.mul_mem hr ra,(D d).mul_mem dr (le da),b*z,L.mul_mem lb hz,
      (D d).mul_mem (le db) dz,?_⟩
    calc
      _ = r*(r⁻¹*y*z⁻¹)*z := by group
      _ = _ := by rw [e];group
end

end
end DuCT
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeSection Filter Topology
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}
open TMA

namespace InnerRad

def delta (A : Data F n r) (a : A.G) (g : TMA.G F) : GM n (B F) :=
  a.val⁻¹ * (Units.map (A.tw g).toMonoidHom a.val) * (A.d g).val

lemma delta_eq (a : A.G) (g : TMA.G F) (x : M n (B F)) :
    twist g (A.σ g) (delta A a g) x = EnvB.cj a.val (A.tw g (iso a.val x)) := by
  rw [A.tw_eq,iso,map_mul,map_mul,EnvB.cj]
  rw [twist_eq,twist_eq,twist_eq,twist_eq]
  let f := fun y : M n (B F) => Matrix.of fun i j => g (y ((A.σ g)⁻¹ i) ((A.σ g)⁻¹ j))
  change (a.val.inv * A.tw g a.val.val * (A.d g).val.val) * f x *
      ((A.d g).val.inv * (A.tw g a.val.inv * a.val.val)) =
      a.val.inv * (((A.d g).val.val * f a.val.val * (A.d g).val.inv) *
      ((A.d g).val.val * f x * (A.d g).val.inv) *
      ((A.d g).val.val * f a.val.inv * (A.d g).val.inv)) * a.val.val
  rw [A.tw_eq,twist_eq,twist_eq]
  simp only [Matrix.mul_assoc,f]

lemma uniso {E : Type} [Field E] (j : GM n E) (x : M n E) :
    j.val * (j.inv * x * j.val) * j.inv = x := by
  rw [←mul_assoc,←mul_assoc,j.val_inv,one_mul,mul_assoc,j.val_inv,mul_one]

lemma sep_inv {x : GM n (B F)} (h : DualSupport.sep x.val) :
    DualSupport.sep x.inv := by
  let K := separableClosure F (B F)
  let y : M n K := Matrix.of fun i j => ⟨x.val i j,mem_separableClosure_iff.mpr (h i j)⟩
  let e := algebraMap K (B F)
  have hd : x.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp x.isUnit).ne_zero
  have he : x.inv = e.mapMatrix y⁻¹ :=
    (Matrix.inv_eq_right_inv x.val_inv).symm.trans (minv e y hd).2
  rw [he]
  exact fun i j => mem_separableClosure_iff.mp (y⁻¹ i j).property

lemma delta_fix {a : A.G} (ha : DualSupport.sep a.val.val) (x : M n (B F)) :
    fixM (delta A a) A.σ x ↔ A.ds (iso a.val x) := by
  have hh := sep_inv ha
  constructor
  · rintro ⟨hs,h⟩
    refine ⟨RadA.sprod (RadA.sprod ha hs) hh,fun g => ?_⟩
    have e := h g
    rw [delta_eq] at e
    exact (uniso a.val _).symm.trans (congrArg (iso a.val) e)
  rintro ⟨hs,h⟩
  constructor
  · have e : a.val.inv * iso a.val x * a.val.val = x := uniso a.val⁻¹ x
    have se : DualSupport.sep (a.val.inv * iso a.val x * a.val.val) :=
      RadA.sprod (RadA.sprod hh hs) ha
    rwa [e] at se
  intro g
  rw [delta_eq,h]
  exact uniso a.val⁻¹ x

lemma tor_eq (b : Lattice r) (a : A.G) (t : Fˣ) :
    iso a.val (RadA.tor (grade A.w b) (Units.map (algebraMap F (B F)).toMonoidHom t)) =
      A.ch b a t := by
  simp only [iso,Data.ch,RadA.tor,Units.val_zpow_eq_zpow_val,Units.coe_map]
  rfl

lemma align (p : ℕ) [Fact p.Prime] [CharP F p] [Infinite F]
    (hp : Pinned A u τ L) (b : Lattice r) {a : A.G} (ha : DualSupport.sep a.val.val)
    (hd : ∀ t, A.ds (A.ch b a t)) : DuCT.Aligned A.G (grade A.w b) (delta A a) A.σ := by
  obtain ⟨m,_,⟨P⟩⟩ := hp.rep p
  apply DuCT.aligned
  · intro t
    rw [delta_fix ha,tor_eq]
    exact hd t
  · intro g x hx
    let y := a * (⟨x,hx⟩ : A.G) * a⁻¹
    obtain ⟨z,hz⟩ := EnvB.twisted hp.equations P.stable (d:=fun g => (A.d g).val)
      (fun g => (A.d g).property) g y.val y.property
    refine ⟨(a⁻¹*z*a).val,(a⁻¹*z*a).property,?_⟩
    rw [delta_eq,A.tw_eq]
    exact congrArg (EnvB.cj a.val) hz
  intro x hx
  let y := a * (⟨x,hx⟩ : A.G) * a⁻¹
  obtain ⟨c,hc⟩ := P.frame.combine _ (EnvB.gmem y)
  have e : lin (EnvB.cj a.val ∘ P.b) c = x.val := by
    rw [← EnvB.cj_lin,hc]
    exact uniso a.val⁻¹ x.val
  rw [←e]
  refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  change fixM (delta A a) A.σ (EnvB.cj a.val (P.b i))
  rw [delta_fix ha,A.ds_iff]
  have ei : iso a.val (EnvB.cj a.val (P.b i)) = P.b i := uniso a.val _
  rw [ei]
  exact P.frame.fix i

end InnerRad

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeSection Filter Topology
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}
open TMA

namespace InnerRad

variable {a : A.G} {v : Place F}

theorem loc_delta (ha : DualSupport.sep a.val.val)
    (W : ValuationSubring (B F)) (x : M n (E W)) :
    x ∈ closure (source (delta A a) A.σ (coeV W)) ↔
      iso (ICv.mp (coeV W) a.val) x ∈ closure (source (fun g => (A.d g).val) A.σ (coeV W)) := by
  let e := coeV W
  let t := ICv.mp e a.val
  have mp (z) : e.mapMatrix (iso a.val z) = iso t (e.mapMatrix z) := by
    rw [iso,map_mul,map_mul]
    rfl
  constructor
  · intro h
    apply map_mem_closure (f:=iso t) (cd t) h
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨_,(A.ds_iff _).mp ((delta_fix ha _).mp hy),(mp y).symm⟩
  intro h
  rw [←uniso t⁻¹ x]
  apply map_mem_closure (f:=iso t⁻¹) (cd t⁻¹) h
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨iso a.val⁻¹ y,(delta_fix ha _).mpr ?_,?_⟩
  · rw [show iso a.val (iso a.val⁻¹ y) = y from uniso _ _]
    exact (A.ds_iff _).mpr hy
  · change _ = e.mapMatrix (a.val.inv * y * a.val.val)
    rw [map_mul,map_mul]
    rfl

theorem conj_good (hp : Pinned A u τ L) {D : Type} [Field D] (e : B F →+* D)
    {t : GM n D} (ht : ICv.good A.S t) (x : GM n D) :
    ICv.good A.S (t*x*t⁻¹) ↔ ICv.good A.S x := by
  letI := e.toAlgebra
  obtain ⟨Q,hQ⟩ := ICv.groupE e A.S A.G hp.equations
  rw [←hQ,←hQ]
  have h := (hQ _).mpr ht
  constructor
  · intro hy
    simpa only [mul_assoc,inv_mul_cancel,inv_mul_cancel_left,mul_one] using Q.mul_mem (Q.inv_mem h) (Q.mul_mem hy h)
  exact fun hx => Q.mul_mem (Q.mul_mem h hx) (Q.inv_mem h)

theorem frame_good (hp : Pinned A u τ L) (hc : Valid A C) (a : A.G) (v : Place F) :
    ICv.good A.S (C.frame A a v) := by
  letI := (coeV (V v)).toAlgebra
  obtain ⟨Q,hQ⟩ := ICv.groupE (coeV (V v)) A.S A.G hp.equations
  exact (hQ _).mp (Q.mul_mem ((hQ _).mpr (hc.chart v).1)
    ((hQ _).mpr (ICv.go _ ((hp.equations _).mp a.property))))

theorem frame_reg (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] (hc : Valid A C) (a : A.G) :
    ∀ᶠ v in cofinite, intPair (O (V v)) (C.frame A a v) := by
  filter_upwards [hc.integral, eReg (ZMod p) V hc.comap a.val.val,
    eReg (ZMod p) V hc.comap a.val.inv] with v h ha hi
  exact ⟨rmul (fun i j => (h i j).1) ha,rmul hi (fun i j => (h i j).2)⟩

variable {H : ∀ v, Subgroup (GM n (E (V v)))}

theorem frame_mem (hp : Pinned A u τ L) (hc : Valid A C) (ha : DualSupport.sep a.val.val)
    (hH : DuCT.localOK (delta A a) A.σ A.S V H)
    (v : Place F) (x : GM n (E (V v))) :
    MulAut.conj (C.frame A a v) x ∈ C.H v ↔ x ∈ H v := by
  rw [hc.subgroup,hH,MulAut.conj_apply,conj_good hp (coeV (V v)) (frame_good hp hc _ _) x,
    loc_delta ha,localSet_eq]
  let j := C.j v
  let b := ICv.mp (coeV (V v)) a.val
  have e : C.frame A a v * x * (C.frame A a v)⁻¹ = j * (b*x*b⁻¹) * j⁻¹ := by
    change (j*b)*x*(j*b)⁻¹ = _
    group
  rw [e]
  have l : (C.j v).inv * (j * (b*x*b⁻¹) * j⁻¹).val * (C.j v).val = iso b x.val :=
    uniso j⁻¹ (iso b x.val)
  rw [l]

theorem pair_conj {D : Type} [Field D] [TopologicalSpace D] [IsTopologicalRing D]
    [T2Space D] [IsTopologicalDivisionRing D] (W : ValuationSubring D) {x t : GM n D}
    (ht : intPair W t) (hx : intPair W x) : intPair W (MulAut.conj t x) :=
  ⟨rmul (rmul ht.1 hx.1) ht.2,rmul ht.1 (rmul hx.2 ht.2)⟩

theorem places (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] (hp : Pinned A u τ L) (hc : Valid A C) (a : A.G) :
    ∃ H : ∀ v, Subgroup (GM n (E (V v))),
       DuCT.localOK (delta A a) A.σ A.S V H ∧
       (∀ v, IsOpen (RadA.Kloc V H v : Set (H v))) ∧
       ∀ v, IsCompact (RadA.Kloc V H v : Set (H v)) := by
  choose H hH _ ho hk using fun v => TMA.setup (delta A a) A.σ v (V v) (hc.comap v)
    (ZMod p) 1 A.S A.G hp.equations
  refine ⟨H,fun v x => ?_,ho,hk⟩
  rw [hH]
  simp only [iso,inv_one,Units.val_one,show (1 : GM n (E (V v))).inv = 1 from rfl,
    one_mul,mul_one]

end InnerRad

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeSection Filter Topology
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}
open TMA

namespace InnerRad
variable {a : A.G}
    {H : ∀ v, Subgroup (GM n (E (V v)))}

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 1600000 in
theorem transport
    (hp : Pinned A u τ L) (hc : Valid A C) (ha : DualSupport.sep a.val.val)
    (hH : DuCT.localOK (delta A a) A.σ A.S V H)
    (hr : ∀ᶠ v in cofinite, intPair (O (V v)) (C.frame A a v)) :
    ∃ f : TMA.A V H →* C.Ad, Continuous f ∧ Function.Surjective f ∧
      (∀ x v, C.radMatrix A a v (f x) = (x v).val) ∧
      ∀ x ∈ DuCT.ratSG V H (delta A a) A.σ, C.rat A (f x) := by
  let t := C.frame A a
  let e := fun v => MulAut.conj (t v)
  let ρ : ∀ v, H v → C.H v :=
    fun v x => ⟨e v x.val,(frame_mem hp hc ha hH v _).mpr x.property⟩
  have filt : ∀ᶠ v in cofinite, Set.MapsTo (ρ v)
      (RadA.Kloc V H v : Set (H v)) (C.K v : Set (C.H v)) := by
    filter_upwards [hr] with v ht
    intro x hx
    have hp' := pair_conj (O (V v)) ht (show intPair (O (V v)) x.val from hx)
    exact (hc.level _ _).mpr fun i j => ⟨hp'.1 i j,hp'.2 i j⟩
  let f : TMA.A V H →* C.Ad :=
    { toFun := RestrictedProduct.map ρ filt
      map_one' := RestrictedProduct.ext _ _ (fun v => Subtype.ext (map_one (e v)))
      map_mul' := fun x y => RestrictedProduct.ext _ _ fun v =>
        Subtype.ext (map_mul (e v) (x v).val (y v).val) }
  have fe (v) (x : TMA.A V H) : (f x v).val = e v (x v).val := rfl
  have cρ (v) : Continuous (ρ v) :=
    (show Continuous (fun x : H v => e v x.val) from
      (continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have cf : Continuous f :=
    RestrictedProduct.mapAlong_continuous (fun v => ↥(H v)) (fun v => ↥(C.H v)) 
      (𝓕₁ := cofinite) (𝓕₂ := cofinite)
      (A₁:=fun v => (RadA.Kloc V H v : Set (H v))) (A₂:=fun v => (C.K v : Set (C.H v)))
      id tendsto_id ρ filt cρ
  have rev (v) (x : GM n (E (V v))) :
      e v (MulAut.conj (t v)⁻¹ x) = x := by
    dsimp only [e,MulAut.conj_apply]
    group
  refine ⟨f,cf,?_,?_,?_⟩
  · intro x
    let y : ∀ v, H v := fun v => ⟨MulAut.conj (t v)⁻¹ (x v).val,
      (frame_mem hp hc ha hH v _).mp (by
        change e v _ ∈ C.H v
        rw [rev]
        exact (x v).property)⟩
    have fy : ∀ᶠ v in cofinite, y v ∈ RadA.Kloc V H v := by
      filter_upwards [hr,x.property] with v ht hx
      have h' := (hc.level v _).mp hx
      have i : intPair (O (V v)) (x v).val :=
        ⟨fun i j => (h' i j).1, fun i j => (h' i j).2⟩
      exact pair_conj (O (V v)) (show intPair (O (V v)) (t v)⁻¹ from ⟨ht.2,ht.1⟩) i
    exact ⟨⟨y,fy⟩,RestrictedProduct.ext _ _ fun v => Subtype.ext (rev v (x v).val)⟩
  · intro x v
    change MulAut.conj (t v)⁻¹ (f x v).val = _
    rw [fe]
    dsimp only [e,MulAut.conj_apply]
    group
  · rintro x ⟨y,hy,he⟩
    refine ⟨iso a.val y,(delta_fix ha _).mp hy,fun v => ?_⟩
    have ey : (x v).val.val = (coeV (V v)).mapMatrix y := he v
    rw [fe]
    let j := C.j v
    let b := ICv.mp (coeV (V v)) a.val
    have eq : e v (x v).val = j * (b * (x v).val * b⁻¹) * j⁻¹ := by
      change (j*b) * _ * (j*b)⁻¹ = _
      group
    rw [eq,iso,map_mul,map_mul,Units.val_mul,Units.val_mul,Units.val_mul,Units.val_mul,ey]
    rfl

end InnerRad

set_option maxHeartbeats 1600000 in
theorem radCompact (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] (hp : Pinned A u τ L) (hc : Valid A C)
    (b : Lattice r) (a : A.G) (ha : DualSupport.sep a.val.val) (hd : ∀ t, A.ds (A.ch b a t)) :
    ∃ J : Subgroup C.Ad, IsCompact (J : Set C.Ad) ∧ J ≤ C.radical A b a ∧
      ∀ z ∈ C.radical A b a, ∃ q, C.rat A q ∧ ∃ y ∈ J, z = q*y := by
  let : Infinite (RatFunc (ZMod p)) := Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p))
  let : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc (ZMod p)) F).injective
  let : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p
    (Fact.out : p.Prime).ne_zero
  obtain ⟨H,hH,ho,hK⟩ := InnerRad.places p hp hc a
  let : Fact (∀ v, IsOpen (RadA.Kloc V H v : Set (H v))) := ⟨ho⟩
  obtain ⟨f,cf,sf,ef,rf⟩ := InnerRad.transport hp hc ha hH (InnerRad.frame_reg p hc a)
  have hal := InnerRad.align p hp b ha hd
  have tor : ∀ t : (B F)ˣ, ∃ g ∈ A.G, g.val = RadA.tor (grade A.w b) t :=
    RadA.dg A.w b hp.modelG.2.2.2.2.1
  obtain ⟨J,hJ,hle,fac⟩ := DuCT.factorAll hp.equations p hal (ZMod p) hc.comap hH tor hK
  have iff (x : TMA.A V H) :
      f x ∈ C.radical A b a ↔ x ∈ RadA.filt V H (grade A.w b) 0 := by
    change C.rad A b a (f x) ↔ _
    rw [C.rad_iff_depth]
    simp only [ef]
    rfl
  refine ⟨J.map f,?_,?_,?_⟩
  · rw [Subgroup.coe_map]
    exact hJ.image cf
  · rintro _ ⟨x,hx,rfl⟩
    exact (iff x).mpr (hle hx)
  intro z hz
  obtain ⟨x,rfl⟩ := sf z
  obtain ⟨q,hq,_,y,hy,_,e⟩ := fac 0 x ((iff x).mp hz)
  exact ⟨f q,rf q hq,f y,⟨y,hy,rfl⟩,by rw [e,map_mul]⟩

end
end DualSupport
end

section
/-! Conjugation by a rational torus point regular off one place
shrinks the compact set of radical representatives away from that place.
The finite approximation and power bounds are used in the diagonal basis. -/
section
/-!
Uniform bounds on compact sets in a restricted product.
The group will be observed through its matrix entries minus those of the identity.
-/

open Filter Topology

namespace UCon

section
variable {Y : Type} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
variable {J : Type} {R : J → Type} [∀ j, TopologicalSpace (R j)]
  [∀ j, Zero (R j)] [∀ j, T2Space (R j)]

theorem control (B L : Subgroup Y) (C : Set Y) (hB : IsCompact (B : Set Y))
    (hL : IsOpen (L : Set Y)) (hC : IsCompact C)
    (f : ∀ j : J, Y → R j) (hf : ∀ j, Continuous (f j))
    (hsep : ∀ z, (∀ j, f j z = 0) → z = 1) :
    ∃ T : Finset J, ∃ U : ∀ j : J, Set (R j), (∀ j, U j ∈ 𝓝 0) ∧
      ∀ z ∈ B, (∀ j ∈ T, f j z ∈ U j) → ∀ y ∈ C, y⁻¹ * z * y ∈ L := by
  classical
  let bad : Set (Y × Y) := ((B : Set Y) ×ˢ C) ∩
    {p | p.2⁻¹ * p.1 * p.2 ∉ L}
  have hb : IsCompact bad :=
    (hB.prod hC).inter_right (hL.isClosed_compl.preimage
      ((continuous_snd.inv.mul continuous_fst).mul continuous_snd))
  let e : Y × Y → ∀ j, R j := fun p j => f j p.1
  have he : Continuous e := continuous_pi fun j => (hf j).comp continuous_fst
  have hz : (0 : ∀ j, R j) ∉ e '' bad := by
    rintro ⟨⟨z,y⟩,⟨_,h⟩,eq⟩
    apply h
    change y⁻¹ * z * y ∈ L
    rw [hsep z (fun j => congrFun eq j),mul_one,inv_mul_cancel]
    exact L.one_mem
  have hn := (hb.image he).isClosed.isOpen_compl.mem_nhds hz
  rw [nhds_pi] at hn
  obtain ⟨T,U,hu,hs⟩ := Filter.mem_pi'.mp hn
  refine ⟨T,U,hu,fun z hz hu' y hy => ?_⟩
  by_contra hn
  exact hs (show e (z,y) ∈ Set.pi (T : Set J) U from fun j hj => hu' j hj)
    ⟨(z,y),⟨⟨hz,hy⟩,hn⟩,rfl⟩

theorem regularOutside {P : Type} (B : Subgroup Y) (W : Set Y)
    (hB : IsOpen (B : Set Y)) (hW : IsCompact W)
    (regular : P → Y → Prop) (hr : ∀ z, ∀ᶠ v in cofinite, regular v z)
    (hm : ∀ v x, regular v x → ∀ y, x⁻¹ * y ∈ B → regular v y) :
    ∃ S : Finset P, ∀ v ∉ S, ∀ y ∈ W, regular v y := by
  classical
  let U := fun x : Y => {y | x⁻¹ * y ∈ B}
  have ho (x) : IsOpen (U x) := hB.preimage (continuous_const.mul continuous_id)
  have hc : W ⊆ ⋃ x, U x := by
    intro x _
    apply Set.mem_iUnion.mpr
    exact ⟨x,show x⁻¹ * x ∈ B by rw [inv_mul_cancel]; exact B.one_mem⟩
  obtain ⟨s,hs⟩ := hW.elim_finite_subcover U ho hc
  have ha : ∀ᶠ v in cofinite, ∀ x ∈ s, regular v x :=
    (eventually_all_finite s.finite_toSet).mpr (fun x _ => hr x)
  have h := eventually_cofinite.mp ha
  refine ⟨h.toFinset,fun v hv y hy => ?_⟩
  have hv' : ∀ x ∈ s, regular v x := by
    by_contra hn
    exact hv (h.mem_toFinset.mpr hn)
  obtain ⟨x,hx,hy⟩ := Set.mem_iUnion₂.mp (hs hy)
  exact hm v x (hv' x hx) y hy
end

theorem smallMultipliers {Y R : Type} [TopologicalSpace Y]
    [MulZeroClass R] [TopologicalSpace R] [ContinuousMul R]
    (W : Set Y) (hw : IsCompact W) (f : Y → R) (hf : Continuous f)
    (u : Set R) (hu : u ∈ 𝓝 (0 : R)) :
    ∀ᶠ t in 𝓝 (0 : R), ∀ z ∈ W, t * f z ∈ u := by
  obtain ⟨u',hs,ho,hz⟩ := mem_nhds_iff.mp hu
  obtain ⟨r,q,hro,_,hr,hq,hrq⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : R))) hw
    (ho.preimage (continuous_fst.mul (hf.comp continuous_snd)))
    (by
      rintro ⟨a,y⟩ ⟨ha,_⟩
      change a * f y ∈ u'
      rw [show a = 0 from ha,zero_mul]
      exact hz)
  filter_upwards [hro.mem_nhds (hr rfl)] with a ha y hy
  exact hs (hrq (show (a,y) ∈ r ×ˢ q from ⟨ha,hq hy⟩))

end UCon
end

section
namespace UCon

open ResearchSupport.Defs.Ramanujan

/-- A function regular away from one place, vanishing at a prescribed finite set
away from that place. We compare the reductions of two powers of a function
with a single pole. -/
theorem scalar (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (v₀ : {v : ValuationSubring F // IsDiscreteValuationRing v})
    (T : Finset {v : ValuationSubring F // IsDiscreteValuationRing v}) :
    ∃ c : Fˣ, (∀ v : {v : ValuationSubring F // IsDiscreteValuationRing v},
      v ≠ v₀ → (c : F) ∈ v.val) ∧
      ∀ v ∈ T, v ≠ v₀ → (↑(c⁻¹) : F) ∉ v.val := by
  classical
  let k := ZMod p
  let : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsDiscreteValuationRing v₀.val := v₀.property
  obtain ⟨t, ht, hreg⟩ := existsOnlyPole (ZMod p) F v₀.val
  have hpole : 1 < v₀.val.valuation t := by
    rw [← not_le, v₀.val.valuation_le_one_iff]
    exact ht
  have integral (n : ℕ) (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
      (hv : v ≠ v₀) : t ^ n ∈ v.val :=
    pow_mem (hreg v.val v.property (fun he => hv (Subtype.ext he))) n
  let S := T.erase v₀
  let R := fun v : S => IsLocalRing.ResidueField v.val.val
  have finR (v : S) : Finite (R v) := by
    let : IsDiscreteValuationRing v.val.val := v.val.property
    let w := asCurvePlace k v.val.val
    obtain ⟨a, ha, hfd, hsep⟩ := coordinateFromLocalParameter w
    have := AlgebraicCurve.isCurveOver_of_transcendental ha hfd hsep
    have : Module.Finite k w.ResidueField := AlgebraicCurve.IsCurveOver.finite_residueField w
    exact (Module.finite_of_finite k : Finite w.ResidueField)
  let reduce : ℕ → ∀ v : S, R v := fun n v =>
    IsLocalRing.residue _ ⟨t ^ n, integral n v.val (Finset.mem_erase.mp v.property).1⟩
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite reduce
  have hne : t ^ i - t ^ j ≠ 0 := by
    intro h
    apply hij
    apply (pow_right_strictMono₀ hpole).injective
    simpa only [map_pow] using congrArg v₀.val.valuation (sub_eq_zero.mp h)
  have hc (v : {v : ValuationSubring F // IsDiscreteValuationRing v}) (hv : v ≠ v₀) :
      t ^ i - t ^ j ∈ v.val := sub_mem (integral i v hv) (integral j v hv)
  let c := Units.mk0 (t ^ i - t ^ j) hne
  refine ⟨c, hc, ?_⟩
  intro v hv hvo hinv
  let x : v.val := ⟨t ^ i - t ^ j, hc v hvo⟩
  let y : v.val := ⟨(↑(c⁻¹) : F), hinv⟩
  have hx : IsLocalRing.residue v.val x = 0 := by
    change IsLocalRing.residue v.val
      ((⟨t ^ i, integral i v hvo⟩ : v.val) - ⟨t ^ j, integral j v hvo⟩) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (congrFun heq (⟨v, Finset.mem_erase.mpr ⟨hvo, hv⟩⟩ : S))
  have hxy : x * y = 1 := Subtype.ext (show (c : F) * ↑(c⁻¹) = 1 from c.mul_inv)
  have h := congrArg (IsLocalRing.residue v.val) hxy
  rw [map_mul, hx, zero_mul, map_one] at h
  exact zero_ne_one h

end UCon
end

section
open ResearchSupport.Defs.Ramanujan TMA Filter Topology

namespace UCon

open scoped Valued in
private theorem localDecay {F : Type} [Field F] (W : ValuationSubring F)
    [IsDiscreteValuationRing W] (c : Fˣ) (hc : (↑(c⁻¹) : F) ∉ W) :
    Tendsto (fun n : ℕ => (WithVal.toVal W.valuation (c : F)) ^ n) atTop (𝓝 0) := by
  have hv : W.valuation (c : F) < 1 := by
    by_contra! h
    apply hc
    rw [← W.valuation_le_one_iff, Units.val_inv_eq_inv_val, map_inv₀]
    exact (inv_le_one₀ (zero_lt_one.trans_le h)).mpr h
  have : W.valuation.IsRankOneDiscrete := ValuationSubring.isRankOneDiscrete_valuation W
  let R := WithVal W.valuation
  have : (Valued.v (R := R)).IsRankOneDiscrete := by
    constructor
    rw [WithVal.valueGroup_eq]
    exact Valuation.IsRankOneDiscrete.exists_generator_lt_one W.valuation
  let _ : (Valued.v (R := R)).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (e := 2) (by norm_num)
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  rw [Valued.toNormedField.norm_lt_one_iff, WithVal.valued_toVal]
  exact hv

theorem decay {F : Type} [Field F] (v : Place F) (V : ValuationSubring (B F))
    (hv : V.comap (algebraMap F (B F)) = v.val)
    (c : Fˣ) (hc : (↑(c⁻¹) : F) ∉ v.val) :
    Tendsto (fun n : ℕ => (emb V (c : F)) ^ n) atTop (𝓝 0) := by
  have : IsDiscreteValuationRing v.val := v.property
  have h := ((TMA.uc v V hv).continuous.tendsto 0).comp (localDecay v.val c hc)
  have e : inc₀ v V (WithVal.toVal v.val.valuation (c : F)) = emb V (c : F) := rfl
  simpa only [Function.comp_def, map_pow, map_zero, e] using h

end UCon
end

section
open ResearchSupport.Defs.Ramanujan TMA Filter Topology

noncomputable section
namespace UCon

variable {F I : Type} [Field F]

def locUnit (V : ValuationSubring (B F)) : Fˣ →* (E V)ˣ :=
  Units.map (emb V).toMonoidHom

def coeff (V : ValuationSubring (B F)) (c : Fˣ) (d : ℤ) : E V :=
  ((locUnit V c) ^ d).val

theorem coeff_nat (V : ValuationSubring (B F)) (c : Fˣ) (a : ℕ) :
    coeff V c (a : ℤ) = (emb V (c : F)) ^ a := by
  rw [coeff,zpow_natCast,Units.val_pow_eq_pow_val]
  rfl

theorem coeff_reg (v : Place F) (V : ValuationSubring (B F))
    (hv : V.comap (algebraMap F (B F)) = v.val)
    {c : Fˣ} (hc : (c : F) ∈ v.val) {d : ℤ} (hd : 0 ≤ d) :
    coeff V c d ∈ O V := by
  rw [← Int.toNat_of_nonneg hd,coeff_nat]
  exact pow_mem ((memV v V hv _).mpr hc) _

theorem offDecay (v : Place F) (V : ValuationSubring (B F))
    (hv : V.comap (algebraMap F (B F)) = v.val)
    (c : Fˣ) (hc : (↑(c⁻¹) : F) ∉ v.val) (d : ℤ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => coeff V (c^n) d) atTop (𝓝 0) := by
  have h := (decay v V hv c hc).pow d.toNat
  rw [zero_pow (show d.toNat ≠ 0 by omega)] at h
  rw [← Int.toNat_of_nonneg hd.le]
  simp only [coeff_nat,Units.val_pow_eq_pow_val,map_pow]
  exact h

set_option maxHeartbeats 1200000 in
theorem chooseScale (p : ℕ) [Fact p.Prime]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (V : Place F → ValuationSubring (B F))
    (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val)
    (v₀ : Place F)
    (T : Finset (Place F × I × I)) (w : I → ℤ)
    (U : ∀ v : Place F, I → I → Set (E (V v)))
    (hu : ∀ v i j, U v i j ∈ 𝓝 0) :
    ∃ c : Fˣ,
      (∀ v : Place F, v ≠ v₀ → (c : F) ∈ v.val) ∧
      (∀ v i j, (v,i,j) ∈ T → v ≠ v₀ → w j < w i →
         coeff (V v) c (w i - w j) ∈ U v i j) := by
  classical
  obtain ⟨a,ha,ha'⟩ := scalar p F v₀ (T.image Prod.fst)
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ e ∈ T, e.1 ≠ v₀ → w e.2.2 < w e.2.1 →
      coeff (V e.1) (a^n) (w e.2.1 - w e.2.2) ∈ U e.1 e.2.1 e.2.2 := by
    refine (eventually_all_finite T.finite_toSet).mpr ?_
    rintro ⟨v,i,j⟩ he
    by_cases h : v ≠ v₀ ∧ w j < w i
    · have ht := offDecay v (V v) (hv v) a
        (ha' v (Finset.mem_image.mpr ⟨(v,i,j),he,rfl⟩) h.1) _ (sub_pos.mpr h.2)
      filter_upwards [ht.eventually (hu v i j)] with n hn _ _
      exact hn
    exact Eventually.of_forall fun _ h₁ h₂ => (h ⟨h₁,h₂⟩).elim
  obtain ⟨n,hn⟩ := h1.exists

  refine ⟨a^n,fun v hv' => ?_,fun v i j h => hn (v,i,j) h⟩
  rw [Units.val_pow_eq_pow_val]
  exact pow_mem (ha v hv') _
end UCon
end
end

section
open ResearchSupport.Defs.Ramanujan TMA RadA Filter Topology

noncomputable section
namespace UCon

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
variable {V : Place F → ValuationSubring (B F)} {H : ∀ v, Subgroup (U I (E (V v)))}

def entry (v : Place F) (i j : I) (x : A V H) : E (V v) :=
  dif (valAt V H v x) i j

theorem continuous_entry (v : Place F) (i j : I) :
    Continuous (entry (V := V) (H := H) v i j) := by
  have e : Continuous (valAt V H v) :=
    continuous_subtype_val.comp (RestrictedProduct.continuous_eval _)
  have h : Continuous (fun x : A V H => (valAt V H v x).val - 1) :=
    (Units.continuous_val.comp e).sub continuous_const
  exact h.matrix_elem i j

theorem entry_sep (x : A V H) (h : ∀ v i j, entry v i j x = 0) :
    x = 1 := by
  refine RestrictedProduct.ext _ _ (fun v => ?_)
  refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
  exact sub_eq_zero.mp (h v i j)

theorem entry_zero {w : I → ℤ} {x : A V H} (hx : x ∈ filt V H w 0)
    (v : Place F) {i j : I} (hij : w i ≤ w j) : entry v i j x = 0 :=
  sub_eq_zero.mpr ((fIff V H w x).mp hx v i j hij)

theorem entry_inv_diag {R : Type} [Field R] {s : Rˣ} {w : I → ℤ} {y : U I R}
    (hy : y.val = tor w s) (x : U I R) (i j : I) :
    dif (y⁻¹ * x * y) i j = (s ^ (w j - w i)).val * dif x i j := by
  have e := twistDeg (x := y⁻¹ * x * y) hy i j
  rw [show y * (y⁻¹ * x * y) * y⁻¹ = x by group] at e
  apply mul_left_cancel₀ (s ^ (w i - w j)).ne_zero
  rw [← e, ← mul_assoc, ← Units.val_mul, ← zpow_add, show w i - w j + (w j - w i) = 0 by omega,
    zpow_zero, Units.val_one, one_mul]

theorem conjugate_entry {w : I → ℤ} {c : Fˣ} {d : A V H}
    (hd : ∀ v, (valAt V H v d).val = tor w (locUnit (V v) c))
    (z : A V H) (v : Place F) (i j : I) :
    entry v i j (d * z * d⁻¹) = coeff (V v) c (w i - w j) * entry v i j z := by
  simp only [entry,map_mul,map_inv]
  exact twistDeg (hd v) i j

theorem normalize {w : I → ℤ} {c : Fˣ} {d : A V H}
    (hd : ∀ v, (valAt V H v d).val = tor w (locUnit (V v) c))
    {z : A V H} (hz : z ∈ filt V H w 0) :
    d⁻¹ * z * d ∈ filt V H w 0 ∧ d * z * d⁻¹ ∈ filt V H w 0 := by
  constructor
  · apply (fIff V H w _).mpr
    intro v i j h
    apply sub_eq_zero.mp
    change entry v i j (d⁻¹ * z * d) = 0
    simp only [entry,map_mul,map_inv]
    rw [entry_inv_diag (hd v),show dif (valAt V H v z) i j = 0 from entry_zero hz v h,mul_zero]
  · apply (fIff V H w _).mpr
    intro v i j h
    apply sub_eq_zero.mp
    change entry v i j (d * z * d⁻¹) = 0
    rw [conjugate_entry hd,entry_zero hz v h,mul_zero]

end UCon
end
end

section
open ResearchSupport.Defs.Ramanujan TMA RadA Filter Topology

noncomputable section
namespace UCon

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
variable {V : Place F → ValuationSubring (B F)} {H : ∀ v, Subgroup (U I (E (V v)))}

theorem integralOfDiff {v : Place F} {x : A V H}
    (h : ∀ i j, entry v i j x ∈ O (V v)) :
    reg (O (V v)) (x v).val.val := by
  intro i j
  have he : (x v).val.val i j - (1 : M I (E (V v))) i j ∈ O (V v) := h i j
  simpa only [sub_add_cancel] using add_mem he (rone (I := I) (O (V v)) i j)

variable [IsTopologicalGroup (A V H)]

set_option maxHeartbeats 620000 in
theorem nearby (v₀ : Place F) (W L : Subgroup (A V H))
    (C : Set (A V H)) (hW : IsCompact (W : Set (A V H))) (hL : IsOpen (L : Set (A V H)))
    (hC : IsCompact C)
    (hop : ∀ v, IsOpen (Kloc V H v : Set (H v)))
    (hcp : ∀ v, IsCompact (Kloc V H v : Set (H v))) :
    ∃ T : Finset (Place F × I × I),
    ∃ u : ∀ v : Place F, I → I → Set (E (V v)),
      (∀ v i j, u v i j ∈ 𝓝 0) ∧
      (∀ v i j, (v,i,j) ∉ T → v ≠ v₀ ∧ u v i j = (O (V v) : Set (E (V v))) ∧
        ∀ z ∈ W, entry v i j z ∈ O (V v)) ∧
      ∀ f : A V H → A V H, (∀ z, f z⁻¹ = (f z)⁻¹) →
        (∀ z ∈ W, ∀ v i j, entry v i j (f z) ∈ u v i j) →
        ∀ z ∈ W, ∀ y ∈ C, y⁻¹ * f z * y ∈ L := by
  classical
  have hb := boxOp V H hop
  have hreg : ∀ x : A V H, ∀ᶠ v in cofinite, x v ∈ Kloc V H v :=
    fun x => RestrictedProduct.eventually _ _ x
  have hm (v) (x : A V H) (hx : x v ∈ Kloc V H v) (y : A V H)
      (h : x⁻¹ * y ∈ boxSG V H) : y v ∈ Kloc V H v := by
    have he : (x⁻¹ * y) v ∈ Kloc V H v := h v
    simpa only [mul_inv_cancel_left] using
      (show (x * (x⁻¹ * y)) v ∈ Kloc V H v from (Kloc V H v).mul_mem hx he)
  obtain ⟨S,hs⟩ := regularOutside _ _ hb hW (fun v x => x v ∈ Kloc V H v) hreg hm
  obtain ⟨D,r,hr,hd⟩ := control (J := Place F × I × I) (R := fun e => E (V e.1))
    (boxSG V H) L C (boxCp V H hcp) hL hC
    (fun e => entry e.1 e.2.1 e.2.2) (fun _ => continuous_entry _ _ _)
    (fun z h => entry_sep z (fun v i j => h (v,i,j)))
  let T : Finset (Place F × I × I) := D ∪ (insert v₀ S ×ˢ Finset.univ)
  let u := fun v i j => (O (V v) : Set (E (V v))) ∩
    (if (v,i,j) ∈ T then r (v,i,j) else Set.univ)
  refine ⟨T,u,?_,?_,?_⟩
  · intro v i j
    apply inter_mem ((Valued.isOpen_valuationSubring _).mem_nhds (zero_mem (O (V v))))
    split
    · exact hr (v,i,j)
    · exact univ_mem
  · intro v i j he
    have hv : v ∉ insert v₀ S := fun hv => he (Finset.mem_union_right D
      (Finset.mem_product.mpr ⟨hv,Finset.mem_univ _⟩))
    rw [Finset.mem_insert,not_or] at hv
    refine ⟨hv.1,by simp [u,he],fun z hz => ?_⟩
    have regz : intPair (O (V v)) (z v).val := hs v hv.2 z hz
    exact rsub regz.1 (rone _) i j
  · intro f hf h z hz y hy
    have hbox : f z ∈ boxSG V H := by
      intro v
      have h1 : reg (O (V v)) (f z v).val.val :=
        integralOfDiff (x := f z) (v := v) (fun i j => (h z hz v i j).1)
      have h2 : reg (O (V v)) (f z⁻¹ v).val.val :=
        integralOfDiff (x := f z⁻¹) (v := v) (fun i j => (h z⁻¹ (W.inv_mem hz) v i j).1)
      rw [hf] at h2
      exact ⟨h1,h2⟩
    refine hd (f z) hbox ?_ y hy
    rintro ⟨v,i,j⟩ he
    have hT : (v,i,j) ∈ T := Finset.mem_union_left _ he
    have h' := (h z hz v i j).2
    rw [ite_eq_left hT] at h'
    exact h'

end UCon
end
end

section
open ResearchSupport.Defs.Ramanujan TMA RadA Filter Topology

noncomputable section
namespace UCon

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
variable {V : Place F → ValuationSubring (B F)} {H : ∀ v, Subgroup (U I (E (V v)))}

theorem arithmeticScaling (p : ℕ) [Fact p.Prime]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val)
    {w : I → ℤ} {σ : G F →* Equiv.Perm I}
    {S : Set (MvPolynomial (ICv.Z I) ℤ)} {G₀ : Subgroup (U I (B F))}
    (hg : ∀ g, g ∈ G₀ ↔ ICv.good S g)
    {δ : G F → U I (B F)} (hw : DuCT.full w δ σ)
    (hl : DuCT.localOK δ σ S V H)
    (ht : ∀ t : (B F)ˣ, ∃ g ∈ G₀, g.val = tor w t)
    (c : Fˣ) :
    ∃ d ∈ DuCT.ratSG V H δ σ, ∀ v, (valAt V H v d).val = tor w (locUnit (V v) c) := by
  obtain ⟨g,mg,eg⟩ := ht (Units.map (algebraMap F (B F)).toMonoidHom c)
  have hd : fixM δ σ g.val := eg.symm ▸ hw c
  obtain ⟨d,md,ed⟩ := DuCT.globalPoint hg (ZMod p) hv hl mg hd
  refine ⟨d,md,fun v => ?_⟩
  rw [ed]
  change (coeV (V v)).mapMatrix g.val = _
  rw [eg,torMap]
  rfl

open scoped Classical
def away (v₀ : Place F) (x : A V H) : A V H :=
  (RestrictedProduct.mulSingle (Kloc V H) v₀ (x v₀))⁻¹ * x

theorem away_self (v₀ : Place F) (x : A V H) : away v₀ x v₀ = 1 := by
  simp [away]

theorem away_ne {v₀ v : Place F} (h : v ≠ v₀) (x : A V H) : away v₀ x v = x v := by
  simp [away,RestrictedProduct.mulSingle_eq_of_ne _ _ h]

theorem away_inv (v₀ : Place F) (x : A V H) : away v₀ x⁻¹ = (away v₀ x)⁻¹ := by
  apply RestrictedProduct.ext
  intro v
  change _ = (away v₀ x v)⁻¹
  by_cases h : v = v₀
  · subst v
    rw [away_self,away_self,inv_one]
  rw [away_ne h,away_ne h]
  rfl

variable [IsTopologicalGroup (A V H)]

set_option maxHeartbeats 900000 in
theorem compactShrink (p : ℕ) [Fact p.Prime]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val)
    (v₀ : Place F)
    (w : I → ℤ) (W L : Subgroup (A V H)) (C : Set (A V H))
    (hW : IsCompact (W : Set (A V H))) (hw : W ≤ filt V H w 0)
    (hL : IsOpen (L : Set (A V H))) (hC : IsCompact C)
    (hop : ∀ v, IsOpen (Kloc V H v : Set (H v)))
    (hcp : ∀ v, IsCompact (Kloc V H v : Set (H v))) :
    ∃ c : Fˣ, ∀ d : A V H,
      (∀ v, (valAt V H v d).val = tor w (locUnit (V v) c)) →

      ∀ z ∈ W, ∀ y ∈ C, y⁻¹ * away v₀ (d * z * d⁻¹) * y ∈ L := by
  classical
  obtain ⟨T,u,hu,he,hend⟩ := nearby v₀ W L C hW hL hC hop hcp
  let q := fun v i j => {l : E (V v) | ∀ z ∈ W, l * entry v i j z ∈ u v i j}
  have hq (v : Place F) (i j : I) : q v i j ∈ 𝓝 0 :=
    smallMultipliers _ hW _ (continuous_entry (V := V) (H := H) v i j) _ (hu v i j)

  obtain ⟨c,hc,hoff⟩ := chooseScale p V hv v₀ T w q hq
  refine ⟨c,fun d hd => ?_⟩
  refine hend (fun z => away v₀ (d*z*d⁻¹)) (by intro z; rw [←away_inv]; congr 1; group) ?_
  intro z hz v i j
  by_cases h : v = v₀
  · subst v
    have e : valAt V H v₀ (away v₀ (d*z*d⁻¹)) = 1 := congrArg Subtype.val (away_self _ _)
    rw [entry,e,dif,Units.val_one,sub_self,Matrix.zero_apply]
    exact mem_of_mem_nhds (hu v₀ i j)
  have e : entry v i j (away v₀ (d*z*d⁻¹)) = entry v i j (d*z*d⁻¹) :=
    congrArg (fun x : H v => dif x.val i j) (away_ne h _)
  rw [e,conjugate_entry hd]
  rcases le_or_gt (w i) (w j) with hij|hij
  · rw [entry_zero (hw hz) v hij,mul_zero]
    exact mem_of_mem_nhds (hu v i j)
  by_cases ht : (v,i,j) ∈ T
  · exact hoff v i j ht h hij z hz
  obtain ⟨_,eq,reg⟩ := he v i j ht
  rw [eq]
  exact mul_mem (coeff_reg v (V v) (hv v) (hc v h) (sub_nonneg.mpr hij.le)) (reg z hz)
end UCon
end
end
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeSection Filter Topology
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}
open TMA

lemma component_one {a : A.G} (v : Place F) (x : C.Ad)
    (h : C.radMatrix A a v x = 1) : x v = 1 := by
  apply Subtype.ext
  apply (MulAut.conj (C.frame A a v)⁻¹).injective
  exact h.trans (map_one _).symm

lemma radSingle {a : A.G} {b : Lattice r} (v : Place F)
    {x : C.Ad} (hx : C.rad A b a x) :
    C.rad A b a (RestrictedProduct.mulSingle C.K v (x v)) := by
  rw [C.rad_iff_depth] at hx ⊢
  intro w
  by_cases h : w = v
  · subst w
    simpa only [Sites.radMatrix,MonoidHom.coe_mk,OneHom.coe_mk,
      RestrictedProduct.mulSingle_eq_same] using hx v
  change RadA.depth _ _ (MulAut.conj (C.frame A a w)⁻¹
    (RestrictedProduct.mulSingle C.K v (x v) w).val)
  rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h,Subgroup.coe_one,map_one]
  exact RadA.depth.one _ _

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 2400000 in
theorem boundedRad (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] (hp : Pinned A u τ L) (hc : Valid A C) :
    BoundedRad A C := by
  intro b _ a ha hd v L₀ hL₀
  let : Infinite (RatFunc (ZMod p)) := Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p))
  let : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc (ZMod p)) F).injective
  let : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p
    (Fact.out : p.Prime).ne_zero
  obtain ⟨H,hH,ho,hK⟩ := InnerRad.places p hp hc a
  let : Fact (∀ v, IsOpen (RadA.Kloc V H v : Set (H v))) := ⟨ho⟩
  obtain ⟨f,cf,sf,ef,rf⟩ := InnerRad.transport hp hc ha hH (InnerRad.frame_reg p hc a)
  have hal := InnerRad.align p hp b ha hd
  have tor : ∀ t : (B F)ˣ, ∃ g ∈ A.G, g.val = RadA.tor (grade A.w b) t :=
    RadA.dg A.w b hp.modelG.2.2.2.2.1
  obtain ⟨J,hJ,hle,fac⟩ := DuCT.factorAll hp.equations p hal (ZMod p) hc.comap hH tor hK
  have iff (x : TMA.A V H) :
      f x ∈ C.radical A b a ↔ x ∈ RadA.filt V H (grade A.w b) 0 := by
    change C.rad A b a (f x) ↔ _
    rw [C.rad_iff_depth]
    simp only [ef]
    rfl

  let W := L₀.comap f
  have hw : IsOpen (W : Set (TMA.A V H)) := hL₀.preimage cf
  obtain ⟨c,hc'⟩ := UCon.compactShrink p hc.comap v (grade A.w b) J W {1}
    hJ hle hw isCompact_singleton ho hK
  obtain ⟨d,md,ed⟩ := UCon.arithmeticScaling p hc.comap hp.equations
    (show DuCT.full _ _ _ from hal.torus) hH tor c
  let g : TMA.A V H → C.H v := fun z => f (d*z*d⁻¹) v
  have cg : Continuous g := (RestrictedProduct.continuous_eval _).comp
    (cf.comp ((continuous_const.mul continuous_id).mul continuous_const))
  refine ⟨g '' (J : Set (TMA.A V H)),hJ.image cg,?_⟩
  intro z hz
  obtain ⟨x,rfl⟩ := sf z
  obtain ⟨q,mq,_,y,hy,_,e⟩ := fac 0 _ (UCon.normalize ed ((iff x).mp hz)).1
  let S := DuCT.ratSG V H (InnerRad.delta A a) A.σ
  have hq : d*q*d⁻¹ ∈ S := S.mul_mem (S.mul_mem md mq) (S.inv_mem md)
  let t := d*y*d⁻¹
  have ht : C.rad A b a (f t) := (iff t).mpr (UCon.normalize ed (hle hy)).2
  have hj : UCon.away v t ∈ W := by
    simpa only [inv_one,one_mul,mul_one] using hc' d ed y hy 1 (Set.mem_singleton _)
  have fj (w : Place F) (x : TMA.A V H) (he : x w = 1) : f x w = 1 := by
    apply component_one (A:=A) (a:=a)
    rw [ef,he,Subgroup.coe_one]
  let s := RestrictedProduct.mulSingle (RadA.Kloc V H) v (t v)
  have eq : f s = RestrictedProduct.mulSingle C.K v (f t v) := by
    apply RestrictedProduct.ext
    intro w
    by_cases hw : w = v
    · subst w
      rw [RestrictedProduct.mulSingle_eq_same]
      apply Subtype.ext
      apply (MulAut.conj (C.frame A a v)⁻¹).injective
      change C.radMatrix A a v (f s) = C.radMatrix A a v (f t)
      rw [ef,ef]
      simp [s]
    rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hw]
    exact fj _ _ (RestrictedProduct.mulSingle_eq_of_ne _ _ hw)
  refine ⟨_,rf _ hq,(f t v),⟨y,hy,rfl⟩,radSingle v ht,
    f (UCon.away v t),hj,fj _ _ (UCon.away_self _ _),?_⟩
  rw [←eq,←map_mul,←map_mul]
  apply congrArg f
  have h : x = d*(q*y)*d⁻¹ := by rw [←e]; group
  change x = _ * (s⁻¹ * t)
  rw [h]
  dsimp only [t]
  group

end
end DualSupport
end

section
namespace DuCT
noncomputable section
open scoped Classical
variable {U : Type} [Group U]

/-- The value of a finite average that has become constant on the entire group. -/
def Mean (g : U → ℂ) (c : ℂ) : Prop :=
  ∃ R : Finset U, R.Nonempty ∧ ∀ z, ∑ y ∈ R, g (y*z) = R.card • c

def Directed (U : Type) [Group U] : Prop :=
  ∀ s : Finset U, ∃ H : Subgroup U, Finite H ∧ ∀ x ∈ s, x ∈ H

lemma Mean.add (hf : Directed U) {f g : U → ℂ} {c d : ℂ}
    (h : Mean f c) (k : Mean g d) : Mean (f+g) (c+d) := by
  obtain ⟨R,hr,he⟩ := h
  obtain ⟨S,hs,hg⟩ := k
  obtain ⟨H,hH,ht⟩ := hf (R ∪ S)
  let := Fintype.ofFinite H
  have e : (Finset.univ.image (fun y : H => y.val)).card = Fintype.card H := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_univ]
  refine ⟨Finset.univ.image (fun y : H => y.val),Finset.univ_nonempty.image _,fun z => ?_⟩
  rw [e,Finset.sum_image Subtype.val_injective.injOn]
  simp only [Pi.add_apply, Finset.sum_add_distrib,smul_add]
  exact congrArg₂ (·+·) (DualSupport.average_larger R H hr
    (fun y hy => ht _ (Finset.mem_union_left _ hy)) f c he z)
    (DualSupport.average_larger S H hs (fun y hy => ht _ (Finset.mem_union_right _ hy)) g d hg z)

lemma Mean.smul {f : U → ℂ} {c : ℂ} (h : Mean f c) (a : ℂ) : Mean (a • f) (a • c) := by
  obtain ⟨R,hr,he⟩ := h
  refine ⟨R,hr,fun z => ?_⟩
  simp only [Pi.smul_apply, ←Finset.smul_sum,he,smul_comm a R.card c]

lemma Mean.right {f : U → ℂ} {c : ℂ} (h : Mean f c) (u : U) : Mean (fun y => f (y*u)) c := by
  obtain ⟨R,hr,he⟩ := h
  exact ⟨R,hr,fun z => by simpa only [mul_assoc] using he (z*u)⟩

lemma Mean.transport {f : U → ℂ} {c : ℂ} (h : Mean f c) (e : U ≃* U) : Mean (f ∘ e) c := by
  obtain ⟨R,hr,he⟩ := h
  refine ⟨R.map e.symm.toEquiv.toEmbedding,hr.map,fun z => ?_⟩
  rw [Finset.sum_map,Finset.card_map,←he (e z)]
  refine Finset.sum_congr rfl fun y _ => ?_
  change f (e (e.symm y * z)) = f (y * e z)
  rw [map_mul,MulEquiv.apply_symm_apply]

theorem linearMean (hf : Directed U) :
    ∃ m : (U → ℂ) →ₗ[ℂ] ℂ, ∀ g c, Mean g c → m g = c := by
  let P : Submodule ℂ (U → ℂ) :=
    { carrier := {f | Mean f 0}
      zero_mem' := ⟨{1},by simp,fun z => by simp⟩, add_mem' := by
        intro f g h k
        simpa only [add_zero] using! Mean.add hf (show Mean f 0 from h) (show Mean g 0 from k)
      smul_mem' := by
        intro a f h
        simpa only [smul_zero] using! Mean.smul (show Mean f 0 from h) a }
  let i : ℂ →ₗ[ℂ] U → ℂ := LinearMap.pi fun _ => LinearMap.id
  let j := P.mkQ.comp i
  have hj : LinearMap.ker j = ⊥ := by
    apply eq_bot_iff.mpr
    intro c hc
    have hz : i c ∈ P := (Submodule.Quotient.mk_eq_zero P).mp hc
    obtain ⟨R,hr,he⟩ := (show Mean (i c) 0 from hz)
    have h0 := he 1
    change (∑ _ ∈ R, c) = R.card • (0 : ℂ) at h0
    rw [Finset.sum_const,smul_zero,nsmul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hr.card_ne_zero)
  obtain ⟨l,hl⟩ := j.exists_leftInverse_of_injective hj
  refine ⟨l.comp P.mkQ,fun g c h => ?_⟩
  obtain ⟨R,hr,he⟩ := h
  have e : P.mkQ g = j c := by
    apply sub_eq_zero.mp
    change P.mkQ g - P.mkQ (i c) = 0
    rw [←map_sub]
    apply (Submodule.Quotient.mk_eq_zero P).mpr
    refine ⟨R,hr,fun z => ?_⟩
    change (∑ y ∈ R, (g (y*z) - c)) = R.card • (0 : ℂ)
    rw [Finset.sum_sub_distrib,he,Finset.sum_const,sub_self,smul_zero]
  rw [LinearMap.comp_apply,e]
  exact LinearMap.congr_fun hl c
end
end DuCT
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeSection Filter Topology
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}
open TMA

namespace InnerRad
open scoped commutatorElement

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 1600000 in
lemma nil (C : Sites V n) (A : Data F n r) (b : Lattice r) (a : A.G) :
    Group.IsNilpotent (C.radical A b a) := by
  let R := C.radical A b a
  let w := grade A.w b
  let ρ := fun v => (C.radMatrix A a v).comp R.subtype
  have h (x : R) (v) : RadA.depth w 1 (ρ v x) := (C.rad_iff_depth A b a _).mp x.property v
  have step (d m : ℕ) (hm : RadA.bound w ≤ d+m)
      (x : R) (hx : ∀ v, RadA.depth w (d+1) (ρ v x)) :
      x ∈ Subgroup.upperCentralSeries R m := by
    induction m generalizing d x with
    | zero =>
      rw [Subgroup.upperCentralSeries_zero,Subgroup.mem_bot]
      refine Subtype.ext (RestrictedProduct.ext _ _ (fun v => ?_))
      apply Subtype.ext
      apply (MulAut.conj (C.frame A a v)⁻¹).injective
      exact ((hx v).finish (by omega)).trans (map_one _).symm
    | succ m ih =>
      apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
      intro y
      apply ih (d+1) (by omega)
      intro v
      have e : ⁅x,y⁆ = x*y*(y*x)⁻¹ := by rw [commutatorElement_def]; group
      rw [e,map_mul,map_mul,map_inv,map_mul]
      have r := hx v
      have s := h y v
      have t := h x v
      exact ((t.mul s).adjust (s.mul t) (fun i _ hi => by
        rw [RadA.lead_mul r s (by omega),RadA.lead_mul s r (by omega),add_comm]) (by omega)).1
  refine ⟨⟨RadA.bound w,eq_top_iff.mpr fun x _ => ?_⟩⟩
  exact step 0 _ (by omega) x (h x)

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R Q : Subgroup G} {f : G → ℂ}

/-- Compact representatives and nilpotence give a uniform finite average. -/
theorem stabilized [Group.IsNilpotent R]
    (hR : ∃ J : Subgroup G, IsCompact (J : Set G) ∧ J ≤ R ∧
      ∀ z ∈ R, ∃ q ∈ Q, ∃ y ∈ J, z = q*y)
    (hl : ∀ q ∈ Q, ∀ x, f (q*x) = f x) (hf : IsLocallyConstant f) (x : G) :
    ∃ c, DuCT.Mean (fun y : R => f (y.val*x)) c := by
  obtain ⟨J,hJ,hjr,h⟩ := hR
  let D := Q.comap R.subtype
  let K := J.comap R.subtype
  have hk : IsCompact (K : Set R) := by
    apply IsInducing.subtypeVal.isCompact_iff.mpr
    have e : Subtype.val '' (K : Set R) = (J : Set G) := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact hz
      exact fun hy => ⟨⟨y,hjr hy⟩,hy,rfl⟩
    exact (congrArg IsCompact e).mpr hJ
  have hd (z : R) : ∃ d ∈ D, ∃ k ∈ K, z = d*k := by
    obtain ⟨q,hq,y,hy,e⟩ := h _ z.property
    have he : q ∈ R := by rw [eq_mul_inv_of_mul_eq e.symm]; exact R.mul_mem z.property (R.inv_mem (hjr hy))
    exact ⟨⟨q,he⟩,hq,⟨y,hjr hy⟩,hy,Subtype.ext e⟩
  let g := fun y : R => f (y.val*x)
  have hg : IsLocallyConstant g := hf.comp_continuous (continuous_subtype_val.mul continuous_const)
  have hdg (d) (hd : d ∈ D) (y) : g (d*y) = g y := by
    change f (d.val*y.val*x) = _
    rw [mul_assoc]
    exact hl d.val hd _
  obtain ⟨S,hs,he⟩ := avg D g hg hdg (fun i h' hh hD hZ =>
    hyOrbit hd i h' hD hZ (cuspFinite hk h' hh))
  have hn : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  refine ⟨(∑ s ∈ S, g (s*1)) / S.card,S,hs,fun z => ?_⟩
  rw [nsmul_eq_mul,mul_div_cancel₀ _ hn]
  exact he z

end
end InnerRad

end
end DualSupport
end

section
namespace DuCT
noncomputable section
open DualSupport
open scoped Classical

variable {G : Type} [Group G] {R Q : Subgroup G}

def term (R : Subgroup G) (m : (R → ℂ) →ₗ[ℂ] ℂ) : Module.End ℂ (G → ℂ) where
  toFun f := fun x => m (fun u : R => f (u.val * x))
  map_add' f g := funext fun x => map_add m (fun u : R => f (u.val*x)) (fun u : R => g (u.val*x))
  map_smul' c f := funext fun x => map_smul m c (fun u : R => f (u.val*x))

lemma term_tr (R : Subgroup G) (m : (R → ℂ) →ₗ[ℂ] ℂ) (f : G → ℂ) (a : G) :
    term R m (tr a f) = tr a (term R m f) := by
  funext x
  change m (fun u : R => f (u.val * x * a)) = m (fun u : R => f (u.val * (x * a)))
  simp only [mul_assoc]

def Normalizes (R : Subgroup G) (q : G) : Prop := ∀ u, u ∈ R ↔ q⁻¹ * u * q ∈ R

lemma inner (q : G) (hq : Normalizes R q) :
    ∃ e : R ≃* R, ∀ u : R, (e u).val = q⁻¹ * u.val * q := by
  let e : R ≃* R :=
    { toFun := fun u => ⟨q⁻¹ * u.val * q, (hq _).mp u.property⟩
      invFun := fun u => ⟨q * u.val * q⁻¹, (hq _).mpr (by
        rw [show q⁻¹ * (q * u.val * q⁻¹) * q = u.val by group]; exact u.property)⟩
      left_inv := fun u => Subtype.ext (show q * (q⁻¹*u.val*q) * q⁻¹ = u.val by group)
      right_inv := fun u => Subtype.ext (show q⁻¹ * (q*u.val*q⁻¹) * q = u.val by group)
      map_mul' := fun u v => Subtype.ext (show q⁻¹ * (u.val*v.val) * q =
          q⁻¹*u.val*q * (q⁻¹*v.val*q) by group) }
  exact ⟨e,fun _ => rfl⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] {f : G → ℂ}
open DualSupport.InnerRad

theorem constantTerm [Group.IsNilpotent R] (hD : Directed R)
    (hR : ∃ J : Subgroup G, IsCompact (J : Set G) ∧ J ≤ R ∧
      ∀ z ∈ R, ∃ q ∈ Q, ∃ y ∈ J, z = q*y)
    (hl : ∀ q ∈ Q, ∀ x, f (q*x) = f x)
    (hf : IsLocallyConstant (fun a => tr a f)) (x₀ : G)
    (hne : ¬ ∃ S : Finset G, S.Nonempty ∧ (∀ y ∈ S, y ∈ R) ∧
      ∀ z ∈ R, ∑ y ∈ S, f (y*z*x₀) = 0) :
    ∃ T : Module.End ℂ (G → ℂ), T f ≠ 0 ∧
      (∀ a, T (tr a f) = tr a (T f)) ∧ IsLocallyConstant (fun a => tr a (T f)) ∧
      (∀ u ∈ R, ∀ x, T f (u*x) = T f x) ∧
      ∀ q ∈ Q, Normalizes R q → ∀ x, T f (q*x) = T f x := by
  obtain ⟨m,hm⟩ := linearMean hD
  let T := term R m
  have loc : IsLocallyConstant f := by
    simpa only [tr,Function.comp_def,one_mul] using hf.comp (fun h => h 1)
  have h (x) : Mean (fun y : R => f (y.val*x)) (T f x) := by
    obtain ⟨c,hc⟩ := stabilized hR hl loc x
    have e : T f x = c := hm _ _ hc
    rwa [e]
  refine ⟨T,?_,term_tr _ _ _,?_,?_,?_⟩
  · intro z
    obtain ⟨S,hS,he⟩ := h x₀
    refine hne ⟨S.image (fun y : R => y.val),hS.image _,?_,?_⟩
    · intro y hy
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hy
      exact u.property
    intro a ha
    rw [Finset.sum_image Subtype.val_injective.injOn]
    have hz := he (⟨a,ha⟩ : R)
    rw [z,Pi.zero_apply,smul_zero] at hz
    exact hz
  · simpa only [T,Function.comp_def,term_tr] using hf.comp (term R m)
  · intro u hu x
    have hh := (h x).right (⟨u,hu⟩ : R)
    change m (fun y : R => f (y.val * (u*x))) = T f x
    simp only [Subgroup.coe_mul,mul_assoc] at hh
    exact hm _ _ hh
  intro q hq hn x
  obtain ⟨e,he⟩ := inner q hn
  have eq : (fun y : R => f (y.val * (q*x))) = (fun y : R => f (y.val*x)) ∘ e := by
    funext y
    rw [Function.comp_apply,he,←hl q hq (q⁻¹ * y.val * q * x)]
    congr 1
    group
  change m (fun y : R => f (y.val * (q*x))) = T f x
  rw [eq]
  exact hm _ _ ((h x).transport e)

end
end DuCT

namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeSection Filter Topology
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}
open TMA

open DuSat DuCT
variable {U : Set (Place F)} {ι : k ≃+* ℂ}
    {B₀ : Place F → Subalgebra ℂ (Z k r → ℂ)} {z : Place F → Z k r} {f : C.Ad → ℂ}

def FailsAt (C : Sites V n) (A : Data F n r) (b : Lattice r) (a : A.G)
    (f : C.Ad → ℂ) (x : C.Ad) := ¬ ∃ S : Finset C.Ad, S.Nonempty ∧ (∀ y ∈ S, C.rad A b a y) ∧
      ∀ z, C.rad A b a z → ∑ y ∈ S, f (y*z*x) = 0

structure Along (C : Sites V n) (A : Data F n r) (b : Lattice r) (a : A.G)
    (ι : k ≃+* ℂ) (U : Set (Place F)) (B₀ : Place F → Subalgebra ℂ (Z k r → ℂ))
    (z : Place F → Z k r) (g : C.Ad → ℂ) : Prop where
  nonzero : g ≠ 0
  smooth : IsLocallyConstant fun a => tr a g
  sphere : ∀ v ∈ U, SphAt A C ι v (B₀ v) (z v) g
  unip : ∀ y, C.rad A b a y → ∀ x, g (y*x) = g x
  fixed : ∀ q, C.rat A q → Normalizes (C.radical A b a) q → ∀ x, g (q*x) = g x

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
theorem along (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] (hp : Pinned A u τ L) (hc : Valid A C)
    (hf : Active A C ι U B₀ z f) (b : Lattice r) (a : A.G) (ha : DualSupport.sep a.val.val)
    (hd : ∀ t, A.ds (A.ch b a t)) (x : C.Ad) (hx : FailsAt C A b a f x) :
    ∃ g, Along C A b a ι U B₀ z g := by
  let : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p
    (Fact.out : p.Prime).ne_zero
  let : Fact (∀ v, IsOpen (C.K v : Set (C.H v))) := ⟨fun v => (hc.topology p hp v).2.1⟩
  let : Group.IsNilpotent (C.radical A b a) := InnerRad.nil C A b a
  obtain ⟨T,hT,htr,hs,hu,hq⟩ := constantTerm (R:=C.radical A b a) (Q:=C.rational A)
    (C.rad_finite A b a p) (radCompact p hp hc b a ha hd) hf.left hf.smooth x hx
  exact ⟨_,hT,hs,fun v hv => (hf.sphere v hv).map T (fun _ => htr _),hu,hq⟩

end
end DualSupport
end
