import Mathlib
import Conjectures.LanglandsBridges.V4BoundedExcursionWeilReconstruction
open TwW ByW MvPolynomial Filter
namespace FCW
noncomputable section
variable {k : Type} [Field k] {n m r : ℕ} {H L : Subgroup (Mat k n)ˣ}
open Exc1198 (Tu Fn)
variable {Γ : Type} [Group Γ]
section
variable {D : Type} {R : Subalgebra k (D → k)}
lemma sel (R : Subalgebra k (D → k)) [Algebra.FiniteType k R] (f : Filter D) [f.NeBot] :
    ∃ t, ∀ x ∈ R, ∀ y ∈ R, (∀ᶠ i in f, x i = y i) → x t = y t := by
  letI := Algebra.FiniteType.isNoetherianRing k R
  let J : Ideal R := Submodule.ofLinearComb {x | ∀ᶠ i in f, x.val i = 0}
    ⟨0,Eventually.of_forall fun _ => rfl⟩ (by
      intro a ha b hb u v
      change ∀ᶠ i in f, u.val i*a.val i + v.val i*b.val i = 0
      exact (Eventually.and ha hb).mono fun i h => by rw [h.1,h.2,mul_zero,mul_zero,add_zero])
  obtain ⟨S,hs,hS⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian J)
  have e : ∀ᶠ t in f, ∀ x ∈ S, x.val t = 0 := by
    apply (eventually_all_finite hs).mpr
    intro x hx
    have h : x ∈ J := by rw [←hS];exact Submodule.subset_span hx
    exact h
  obtain ⟨t,ht⟩ := e.exists
  refine ⟨t,fun x hx y hy he => ?_⟩
  have u : (⟨x,hx⟩:R)-⟨y,hy⟩ ∈ J := he.mono fun i hi => sub_eq_zero.mpr hi
  let v := (Pi.evalRingHom (fun _ : D => k) t).comp R.val.toRingHom
  have le : J ≤ RingHom.ker v := by
    rw [←hS]
    exact Submodule.span_le.mpr (fun x hx => ht x hx)
  exact sub_eq_zero.mp (show x t-y t=0 from le u)

lemma rconst (R : Subalgebra k (D → k)) (a : k) : (fun _ : D => a) ∈ R :=
  R.algebraMap_mem a

lemma rsum {α : Type} [Fintype α] {x : D → α → k} (h : ∀ j, (fun i => x i j) ∈ R) :
    (fun i => ∑ j, x i j) ∈ R := by
  rw [show (fun i => ∑ j, x i j) = ∑ j, (fun i => x i j) from funext fun i => (Finset.sum_apply i Finset.univ (fun j => (fun d => x d j))).symm]
  exact sum_mem fun j _ => h j

def rm (R : Subalgebra k (D → k)) (x : D → Mat k n) := ∀ i j, (fun t => x t i j) ∈ R

lemma rm.mul {x y : D → Mat k n} (hx : rm R x) (hy : rm R y) :
    rm R (fun t => x t*y t) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact rsum (x:=fun t a => x t i a*y t a j) fun a => mul_mem (hx _ _) (hy _ _)

lemma reval {ι : Type} (p : MvPolynomial ι k) {x : D → ι → k}
    (hx : ∀ i, (fun t => x t i) ∈ R) : (fun t => eval (x t) p) ∈ R := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C];exact rconst _ _
  | add p q hp hq => simp only [map_add];exact add_mem hp hq
  | mul_X p i hp => simp only [map_mul,eval_X];exact mul_mem hp (hx i)
end
section
variable {D : Type} {A : Subalgebra k (D → k)} {f : Filter D} {t : D}
def GoodAt (A : Subalgebra k (D → k)) (f : Filter D) (t : D) :=
  ∀ x ∈ A, ∀ y ∈ A, (∀ᶠ i in f, x i = y i) → x t = y t

lemma GoodAt.mat (h : GoodAt A f t) {x y : D → Mat k n} (hx : rm A x) (hy : rm A y)
    (e : ∀ᶠ d in f, x d = y d) : x t = y t := by
  ext i j
  exact h _ (hx i j) _ (hy i j) (e.mono fun d hd => by rw [hd])

lemma GoodAt.unit (h : GoodAt A f t) (cl : Closed L) {x y : D → Mat k n}
    (hx : rm A x) (hy : rm A y)
    (Q : Set (Fn L 1 × k))
    (hq : ∀ q ∈ Q, ∃ p, ∀ z, q.1 z = func p z)
    (he : ∀ᶠ d in f, ∃ u : L, x d = u.val.val ∧ y d = u.val.inv ∧
       ∀ q ∈ Q, q.1 (fun _ => u) = q.2) :
    ∃ u : L, x t = u.val.val ∧ ∀ q ∈ Q, q.1 (fun _ => u) = q.2 := by
  have o : rm A (fun _ => (1 : Mat k n)) := fun _ _ => rconst _ _
  have xy : x t * y t = 1 := h.mat (hx.mul hy) o (by
    filter_upwards [he] with d hd
    obtain ⟨u,hx,hy,_⟩ := hd
    rw [hx,hy,u.val.val_inv])
  have yx : y t * x t = 1 := h.mat (hy.mul hx) o (by
    filter_upwards [he] with d hd
    obtain ⟨u,hx,hy,_⟩ := hd
    rw [hx,hy,u.val.inv_val])
  let v : U k n := ⟨x t,y t,xy,yx⟩
  have vl : v ∈ L := by
    apply cl
    intro p hp
    apply h _ (reval p (x:=fun d => ent (x d)) (fun i => hx i.1 i.2)) _ (rconst _ 0)
    filter_upwards [he] with d hd
    obtain ⟨u,hu,_⟩ := hd
    rw [hu];exact hp u
  refine ⟨⟨v,vl⟩,rfl,?_⟩
  intro q hq'
  obtain ⟨p,hp⟩ := hq q hq'
  let s := fun d (i : ByW.Id n 1) => if i.2.1 then ent (x d) i.2.2 else ent (y d) i.2.2
  have sm : ∀ i, (fun d => s d i) ∈ A := by
    rintro ⟨_,b,i,j⟩
    cases b
    · exact hy i j
    · exact hx i j
  rw [hp]
  apply h _ (reval p (x:=s) sm) _ (rconst _ q.2)
  filter_upwards [he] with d hd
  obtain ⟨u,hu,hv,e⟩ := hd
  rw [←e q hq',hp]
  dsimp only [s]
  rw [hu,hv];rfl
end
variable (c : Context H L) (P : Γ → H) (tr : Γ → k)
  (Q : Γ → Set (Fn L 1 × k))
def windows :=
  ∀ r, ∀ b : Fin r → Γ, ∃ x : Tu L r, traces tr b (values x (pp (P ∘ b))) ∧
    ∀ i, ∀ q ∈ Q (b i), q.1 (fun _ => x i) = q.2
variable (hq : ∀ g, ∀ q ∈ Q g, ByW.reg (fun _ => (P g).val) q.1)
  (hw : windows P tr Q)
variable [IsAlgClosed k] [CharZero k]
include c hq hw in
lemma nice (b : Fin r → Γ) :
    ∃ y : Tu L r, Good (values y (pp (P ∘ b))) ∧ traces tr b (values y (pp (P ∘ b))) ∧
      ∀ i, ∀ q ∈ Q (b i), q.1 (fun _ => y i) = q.2 := by
  obtain ⟨x,ht,he⟩ := hw r b
  obtain ⟨y,hy,ey⟩ := closept c (P ∘ b) x
  refine ⟨y,hy,?_,?_⟩
  · intro w e
    exact (regEq c _ ey _ (wordreg L _ w)).trans (ht w e)
  intro i q h
  refine (regEq c _ ey (fun u => q.1 (fun _ => u i)) ?_).trans (he i q h)
  obtain ⟨⟨p,hp⟩,hg⟩ := hq _ q h
  refine ⟨⟨rename (fun a : ByW.Id n 1 => (i,a.2)) p,fun u => ?_⟩,?_⟩
  · rw [func,eval_rename];exact hp _
  intro a u v e
  exact hg a (fun _ => u i) (fun _ => v i) fun _ => e i

def fit (T : Finset Γ) (Z : Γ → Mat k n) :=
  Z 1 = 1 ∧
  (∀ g ∈ T, Matrix.trace (Z g) = tr g ∧
    ∃ x : L, Z g = x.val.val * (P g).val.val ∧ ∀ q ∈ Q g, q.1 (fun _ => x) = q.2) ∧
  ∀ g ∈ T, ∀ h ∈ T, Z g * Z h = Z (g*h)

include c hw hq in
lemma patches : ∃ m, ∃ u : Γ → Fin m → k, ∀ T : Finset Γ,
    ∃ Y : Fin m → Mat k n, fit P tr Q T (fun g => comb Y (u g)) := by
  classical
  obtain ⟨m,_,a,_,u,hu⟩ := ByW.basis tr n fun r _ b => by
    obtain ⟨x,h,_⟩ := hw r b
    exact ⟨_,h⟩
  refine ⟨m,u,fun T => ?_⟩
  let r := Fintype.card T
  let e := Fintype.equivFin T
  let v := fun i : Fin r => (e.symm i).val
  let b := Fin.append a v
  let s : Fin m → Fin (m+r) := Fin.castAdd r
  have hs : b ∘ s = a := funext (Fin.append_left a v)
  have lift (g : Γ) (h : g∈T) : ∃ i, b i = g := by
    refine ⟨Fin.natAdd m (e ⟨g,h⟩),?_⟩
    unfold b;rw [Fin.append_right a v]
    simp [v]
  obtain ⟨x,hx,ht,he⟩ := nice c P tr Q hq hw b
  let X := values x (pp (P ∘ b))
  refine ⟨X ∘ s,?_,?_,?_⟩
  · simpa using (short hu hx ht s hs [] (by simp)).symm
  · intro g hg
    obtain ⟨i,rfl⟩ := lift g hg
    dsimp only [X];rw [←smallX hu hx ht s hs i]
    exact ⟨by simpa using ht [i] (by simp),x i,rfl,he i⟩
  intro g hg h hh
  obtain ⟨i,rfl⟩ := lift g hg
  obtain ⟨j,rfl⟩ := lift h hh
  dsimp only [X];rw [←smallX hu hx ht s hs i,←smallX hu hx ht s hs j]
  exact smallP hu hx ht s hs i j
include c hw hq in
set_option maxHeartbeats 2000000 in
lemma joint :
    ∃ ψ : Γ → L, let Z := fun g => (ψ g).val.val * (P g).val.val
                 Z 1 = 1 ∧ (∀ g h, Z g * Z h = Z (g*h)) ∧
                 (∀ g, Matrix.trace (Z g) = tr g) ∧
                 (∀ g, ∀ q ∈ Q g, q.1 (fun _ => ψ g) = q.2) := by
  classical
  obtain ⟨m,u,hy⟩ := patches c P tr Q hq hw
  choose Y hY using hy
  let Z := fun (g : Γ) (T : Finset Γ) => comb (Y T) (u g)
  let z := fun a : Fin m × I2 n => fun T => Y T a.1 a.2.1 a.2.2
  let A := Algebra.adjoin k (Set.range z)
  letI : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  obtain ⟨t,h⟩ := sel A atTop
  have ht : GoodAt A atTop t := h
  have mz (g : Γ) : rm A (Z g) := by
    intro i j
    simp only [Z,comb,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply rsum (x:=fun T a => u g a * Y T a i j)
    intro a
    exact mul_mem (rconst _ _) (show z (a,i,j) ∈ A from Algebra.subset_adjoin (Set.mem_range_self _))
  have mg (g : Γ) : ∀ᶠ T : Finset Γ in atTop, g ∈ T := by
    filter_upwards [eventually_ge_atTop {g}] with T h'
    exact h' (Finset.mem_singleton_self _)
  have ze (T) : Z 1 T = 1 := (hY T).1
  have zm (g b : Γ) : ∀ᶠ T in atTop, Z g T * Z b T = Z (g*b) T := by
    filter_upwards [mg g,mg b] with T hg hb
    exact (hY T).2.2 g hg b hb
  have zt (g : Γ) : Matrix.trace (Z g t) = tr g := by
    apply ht _ (rsum (x:=fun T i => Z g T i i) (fun i => mz g i i)) _ (rconst A (tr g))
    filter_upwards [mg g] with T hg
    exact ((hY T).2.1 g hg).1
  have el (g : Γ) : ∃ x : L, Z g t = x.val.val * (P g).val.val ∧
      ∀ q ∈ Q g, q.1 (fun _ => x) = q.2 := by
    have pm : rm A (fun _ => (P g).val.val) := fun i j => rconst _ _
    have im : rm A (fun _ => (P g).val.inv) := fun i j => rconst _ _
    have e := ht.unit c.lc ((mz g).mul im) (pm.mul (mz g⁻¹)) (Q g)
      (fun q h => (hq g q h).1)
    have ev : ∀ᶠ T in atTop, ∃ x : L, Z g T * (P g).val.inv = x.val.val ∧
        (P g).val.val * Z g⁻¹ T = x.val.inv ∧ ∀ q ∈ Q g, q.1 (fun _ => x) = q.2 := by
      filter_upwards [mg g,zm g g⁻¹] with T hg he
      obtain ⟨x,hx,test⟩ := ((hY T).2.1 g hg).2
      change Z g T = x.val.val * (P g).val.val at hx
      rw [mul_inv_cancel,ze,hx,mul_assoc] at he
      refine ⟨x,by rw [hx,mul_assoc,(P g).val.val_inv,mul_one],?_,test⟩
      have h' := congrArg (fun r => x.val.inv * r) he
      simpa only [←mul_assoc,x.val.inv_val,one_mul,mul_one] using h'
    obtain ⟨x,hx,hq'⟩ := e ev
    refine ⟨x,?_,hq'⟩
    rw [←hx,mul_assoc,(P g).val.inv_val,mul_one]
  choose ψ hψ hq' using el
  refine ⟨ψ,?_⟩
  dsimp only
  simp_rw [←hψ]
  exact ⟨ze _,fun g b => ht.mat ((mz g).mul (mz b)) (mz _) (zm _ _),zt,hq'⟩

end
end FCW
open FCW

set_option maxHeartbeats 8200000 in

theorem Conjectures.LanglandsBridges.V4FiniteTraceWindowCoherence : (by
  classical
  exact
    ∀ (Γ P : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      (l n r : ℕ) [Fact l.Prime] (k : Type)
      [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k],
    let I := Fin n
    let J := Fin r
    let M := Matrix I I k
    let Z := Bool × I × I
    let coord := fun (a : Mˣ) (i : Z) =>
      if i.1 then a.val i.2.1 i.2.2 else a.inv i.2.1 i.2.2
    ∀ (L : Subgroup Mˣ) (τ : Γ →* Equiv.Perm I) (W : Subgroup Γ)
      (geom : Set Γ) (inertia fr : P → Set Γ)
      (u : I → J → ℤ) (z : P → J → kˣ) (t : P → L)
      (tr : Γ → k) (B : Subalgebra (Padic l) k),
    let van := fun f : MvPolynomial Z k =>
      ∀ x : L, MvPolynomial.eval (coord x.val) f = 0
    let act := fun (g : Γ) (a : M) =>
      Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)
    let perm := fun g : Γ => (Matrix.of fun i j => if i = τ g j then 1 else 0 : M)
    let X := fun m : ℕ => Fin m → L
    let reg := fun (m : ℕ) (y : Fin m → Γ) (f : X m → k) =>
      (∃ p : MvPolynomial (Fin m × Z) k, ∀ x : X m,
        f x = MvPolynomial.eval (fun a => coord (x a.1).val a.2) p) ∧
      ∀ (a : L) (x b : X m),
        (∀ i, (b i).val.val = a.val.val * (x i).val.val * act (y i) a.val.inv) → f b = f x
    let small := fun (m : ℕ) (y : Fin m → Γ) => m ≤ n^2 + 2 ∧ ∀ i, y i ∈ W
    0 < n →
    (∀ f h, van (f*h) → van f ∨ van h) →
    (∀ x : Mˣ, (∀ f, van f → MvPolynomial.eval (coord x) f = 0) → x ∈ L) →
    (∀ N : Subgroup L, N.Normal → (∀ a ∈ N, (a.val.val - 1)^n = 0) → N = ⊥) →
    (∀ g : Γ, ∀ x : L, ∃ y : L, y.val.val = act g x.val.val) →
    IsOpen (τ.ker : Set Γ) → geom ⊆ (W : Set Γ) →
    (∀ v, fr v ⊆ (W : Set Γ) ∧ inertia v ⊆ (W : Set Γ) ∧ inertia v ⊆ (τ.ker : Set Γ)) →
    (∀ v, (t v).val.val = Matrix.diagonal fun i => (∏ j, z v j ^ u i j).val) →
    FiniteDimensional (Padic l) B → (∀ g ∈ W, tr g ∈ B) →
    (∀ a ∈ W, ContinuousOn (fun x => tr (x*a)) geom) →
    (∀ v, ∀ g ∈ inertia v, ∀ a ∈ W, tr (g*a) = tr a) →
    (∀ m,∀ y:Fin m→Γ,(∀ i,y i∈W)→∃ x:X m,
  (∀ w:List (Fin m),w.length≤n^2 + 2→
  Matrix.trace ((w.map (fun i=> (x i).val.val * perm (y i))).prod)=tr ((w.map y).prod))∧
  ∀ i v,y i∈fr v→∀ f,reg 1 (fun _=>y i) f→f (fun _=>x i)=f (fun _=>t v)) →
    ∃ E : ∀ m : ℕ, (Fin m → Γ) → (X m → k) → k,
    (∀ m y, small m y → ∀ c : k, E m y (fun _ => c) = c) ∧
    (∀ m y, small m y → ∀ f h, reg m y f → reg m y h →
      E m y (f+h) = E m y f + E m y h ∧ E m y (f*h) = E m y f * E m y h) ∧
    (∀ m y, small m y → ∀ d : ℕ, d ≤ n^2 + 2 →
      ∀ (s : Fin d → Fin m) (f : X d → k), reg d (y ∘ s) f →
        E m y (fun x => f (x ∘ s)) = E d (y ∘ s) f) ∧
    (∀ m y, small m y → ∀ w : List (Fin m), w.length ≤ n^2 + 2 →
      E m y (fun x => Matrix.trace ((w.map (fun i => (x i).val.val * perm (y i))).prod)) =
        tr ((w.map y).prod)) ∧
    (∀ v, ∀ g ∈ fr v, ∀ f, reg 1 (fun _ => g) f →
      E 1 (fun _ => g) f = f (fun _ => t v))) := by
  classical
  intro Γ Places _ _ _ l n r _ k _ _ _ _ I J M Z coord L d W geom inertia fr u z t tr B van act perm X reg small
  intro hn _ lc rl ha op uw wt tz fd bt ct inert win
  haveI : CharZero k := ⟨fun a b hab => Nat.cast_injective (R:=Padic l) ((algebraMap (Padic l) k).injective (by simpa using hab))⟩
  let P := TJ.perm k d
  have ac (g : Γ) (x : M) : act g x = cj (P g) x := (TJ.permAct d g x).symm
  have pe (g : Γ) : perm g = (P g).val := (TJ.perm_eq k d g).symm
  have lc' : Closed L := closedL fun x hx => lc x fun f hf => hx f fun a h => hf ⟨a,h⟩
  have lr : Red L := fun N h z => rl N h fun v hv => TJ.nilpow (z ⟨v,hv⟩)
  let H := P.range ⊔ L
  have nc : P.range ≤ Subgroup.normalizer (L : Set Mˣ) := by
    apply perNormal d
    intro g x hx
    obtain ⟨y,hy⟩ := ha g ⟨x,hx⟩
    exact ⟨y.val,y.property,hy.trans (ac _ _)⟩
  haveI : Finite P.range := perFin d
  have le : L ≤ H := le_sup_right
  have no : (L.subgroupOf H).Normal := Subgroup.normal_subgroupOf_sup_of_le_normalizer nc
  have fi' : (L.subgroupOf H).FiniteIndex := fi nc
  have c : Context H L := ⟨lc',closedH nc lc',redH lc' le no fi' lr,le,no,fi'⟩
  let Q : W → H := fun g => ⟨P g.val,(le_sup_left : P.range ≤ H) ⟨g.val,rfl⟩⟩
  have rg (m : ℕ) (a : Fin m → Γ) (f : Exc1198.Fn L m) :
      ByW.reg (P ∘ a) f ↔ reg m a f := by
    rw [changeAct]
    simp only [reg,ac]
    rfl
  let T := fun g : W => tr g.val
  let R := fun g : W => {p : Exc1198.Fn L 1 × k |
    ∃ v, g.val ∈ fr v ∧ reg 1 (fun _ => g.val) p.1 ∧ p.1 (fun _ => t v) = p.2}
  have hR : ∀ g, ∀ p ∈ R g, ByW.reg (fun _ => (Q g).val) p.1 := by
    rintro g p ⟨v,_,hp,_⟩
    exact (rg _ _ _).mpr hp
  have hw : windows Q T R := by
    intro m a
    obtain ⟨x,hx,hf⟩ := win m (W.subtype ∘ a) (fun i => (a i).property)
    refine ⟨x,?_,?_⟩
    · intro w h
      have h' := hx w h
      simp only [pe] at h'
      change _ = tr (W.subtype (w.map a).prod)
      rw [map_list_prod,List.map_map]
      exact h'
    rintro i p ⟨v,hv,hp,ht⟩
    exact (hf i v hv p.1 hp).trans ht
  obtain ⟨ψ,h1,hm,ht,hf⟩ := FCW.joint c Q T R hR hw
  let ρ := fun g : Γ => if h : g ∈ W then ψ ⟨g,h⟩ else (1 : L)
  have eψ (g : W) : ρ g.val = ψ g := dif_pos g.property
  refine ⟨fun _ y f => f (ρ ∘ y),fun _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => ⟨rfl,rfl⟩,fun _ _ _ _ _ _ _ _ => rfl,?_,?_⟩
  · intro m y hy w len;clear len
    let a : Fin m → W := fun i => ⟨y i,hy.2 i⟩
    let Z' := fun g : W => (ψ g).val.val * (Q g).val.val
    have e (i : Fin m) : ((ρ ∘ y) i).val.val * perm (y i) = Z' (a i) := by
      rw [Function.comp_apply,pe,eψ (a i)]
    have eq : (w.map (fun i => ((ρ ∘ y) i).val.val * perm (y i))).prod =
        Z' (w.map a).prod := by
      induction w with
      | nil => exact h1.symm
      | cons i w ih =>
        rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,e,ih]
        exact hm _ _
    dsimp only; rw [eq,show Matrix.trace (Z' (w.map a).prod) = tr (W.subtype (w.map a).prod) from ht _,
      map_list_prod,List.map_map]
    rfl
  intro v g hg f h
  let a : W := ⟨g,(wt v).1 hg⟩
  change f (fun _ => ρ g) = _
  rw [eψ a]
  exact hf a (f, f (fun _ => t v)) ⟨v,hg,h,rfl⟩
