-- Adapted from community proof Conjectures.LanglandsBridges.V4IntegralCurvesRootRealization.
-- Source revision d0c6131b52d870a2f0a635b560b87052ed12d9b2, original SHA256 007f4297b9690042b5cd2f4c95ffd9fe28a11b6fbe4bc3bc74b89d9f4ef16e1d.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4IntegralCurvesRootRealization.Recognition

namespace MinWeights.Data
noncomputable section
open Orbit4 PinnedJet PinBundle PinHeight FL ResearchSupport.Defs.Ramanujan.PinOnlyC3
open PinWord
open scoped Classical
variable {r n : ℕ} {D : Finset (Xr r × Xr r)} {d : Data D} {B : d.system.Base}
variable {K : Type} [Field K] {w : Fin n → Xr r} (p : Packet B (Fin n))


def lines (K : Type) [Field K] (p : Packet B (Fin n)) : Set (Kˣ → MatGroup n K) :=
  {a | IntegralLine a ∧ ∀ z, a z ∈ words K p}

def lineWords (S : Set (Kˣ → MatGroup n K)) :=
  Submonoid.closure {x : MatGroup n K | ∃ a ∈ S, x ∈ Set.range a ∨ x⁻¹ ∈ Set.range a}

theorem hit (a : Kˣ → MatGroup n K) (ha : IntegralLine a)
    (h : ∀ z, a z ∈ words K p) (z : Kˣ) :
    a z ∈ lineWords (lines K p) :=
  Submonoid.subset_closure ⟨a,⟨ha,h⟩,.inl ⟨z,rfl⟩⟩

theorem tor_hit (x : SplitPoints r K) : tau K p.w x ∈ lineWords (lines K p) := by
  have h (s : Finset (Fin r)) : tau K p.w (∏ i ∈ s, singleT i (x i)) ∈ lineWords (lines K p) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty,map_one];exact Submonoid.one_mem _
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,map_mul]
      refine Submonoid.mul_mem _ (hit p _ (torLine i) ?_ (x i)) ih
      intro z
      apply Subgroup.subset_closure (k:=gens (tau K p.w).range (U K p) (Vn K p))
      exact Or.inl ⟨_,rfl⟩
  have eq : (∏ i, singleT i (x i)) = x := by
    funext j
    rw [Finset.prod_apply]
    simp [singleT]
  exact eq ▸ h Finset.univ

variable [IsAlgClosed K]
theorem root_hit {A : Matrix (Fin n) (Fin n) ℤ} (ha : Divided A)
    (h : ∀ x : K, curveUnit K A ha x ∈ words K p) (x : K) :
    curveUnit K A ha x ∈ lineWords (lines K p) := by
  have step (y : K) (hy : y ≠ -1) : curveUnit K A ha y ∈ lineWords (lines K p) := by
    have he : y + 1 ≠ 0 := fun e => hy (eq_neg_of_add_eq_zero_left e)
    have hh := hit p _ (rootLine ha) (fun z => h (z.val-1)) (Units.mk0 (y+1) he)
    simpa only [Units.val_mk0,add_sub_cancel_right] using hh
  obtain ⟨y,hy⟩ := Infinite.exists_notMem_finset ({-1,x+1} : Finset K)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hy
  have he : x-y ≠ -1 := fun e => hy.2 (by linear_combination -e)
  have hh := Submonoid.mul_mem _ (step y hy.1) (step (x-y) he)
  rwa [← cu_add,add_sub_cancel] at hh

theorem generates (x : MatGroup n K) : x ∈ words K p ↔ x ∈ lineWords (lines K p) := by
  let L := lineWords (lines K p)
  let H : Subgroup (MatGroup n K) :=
    { carrier := {g | g ∈ L ∧ g⁻¹ ∈ L}
      one_mem' := ⟨L.one_mem,by simp⟩
      mul_mem' := by
        rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
        exact ⟨L.mul_mem ha hb,by rw [mul_inv_rev]; exact L.mul_mem hb' ha'⟩
      inv_mem' := by rintro a ⟨ha,ha'⟩;exact ⟨ha',by rwa [inv_inv]⟩ }
  have hp (i : B.support) (z : K) : U K p i z ∈ L := by
    apply root_hit
    exact fun y => Subgroup.subset_closure (k:=gens (tau K p.w).range (U K p) (Vn K p))
      (Or.inr (Or.inl ⟨i,y,rfl⟩))
  have hm (i : B.support) (z : K) : Vn K p i z ∈ L := by
    apply root_hit
    exact fun y => Subgroup.subset_closure (k:=gens (tau K p.w).range (U K p) (Vn K p))
      (Or.inr (Or.inr ⟨i,y,rfl⟩))
  have hL : words K p ≤ H := by
    apply (Subgroup.closure_le _).mpr
    rintro _ (⟨t,rfl⟩|⟨i,y,rfl⟩|⟨i,y,rfl⟩)
    · exact ⟨tor_hit p t,by rw [← map_inv];exact tor_hit p _⟩
    · exact ⟨hp i y,by unfold U; rw [cu_inv];exact hp i _⟩
    · exact ⟨hm i y,by unfold Vn; rw [cu_inv];exact hm i _⟩
  refine ⟨fun h => (hL h).1,?_⟩
  have hl : L ≤ (words K p).toSubmonoid := by
    apply Submonoid.closure_le.mpr
    rintro g ⟨a,ha,⟨z,e⟩|⟨z,e⟩⟩
    · exact e ▸ ha.2 z
    · exact (words K p).inv_mem_iff.mp (e ▸ ha.2 z)
  exact fun h => hl h

end
end MinWeights.Data

open MinWeights MinWeights.Data FL ResearchSupport.Defs.Ramanujan.PinOnlyC3

theorem Conjectures.LanglandsBridges.V4IntegralCurvesRootRealization : (by
  classical
  exact
    ∀ (r:ℕ) (B:Type) [Field B] [IsAlgClosed B],
    (∀ x:B, IsIntegral (⊥ : Subfield B) x) →
    let J:=Fin r
    let X:=J→ ℤ
    let pair:=fun a b:X=>∑ i,a i * b i
    ∀ (D:Finset (X × X)),
    (∀ d∈D,pair d.1 d.2=2) →
    (∀ d∈D,∀ e∈D,(d.1=e.1 ∨ d.2=e.2) → d=e) →
    (∀ d∈D,∀ e∈D,
      (e.1 - pair e.1 d.2 • d.1,e.2 - pair d.1 e.2 • d.2)∈D) →
    (∀ d∈D,∀ e∈D,e.1 ≠ (2:ℤ) • d.1 ∧ e.2 ≠ (2:ℤ) • d.2) →
    ∃ n:ℕ,
    let M:=fun (R:Type) (s:ℕ)=>Matrix (Fin s) (Fin s) R
    let Z:=fun s:ℕ=>Bool × Fin s × Fin s
    let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i ^ x i
    let T:=fun {R:Type} [Field R] {s:ℕ} (w:Fin s→ X) (t:J→ Rˣ) =>
      Matrix.diagonal fun i=>(ev t (w i)).val
    let coord:=fun {R:Type} {s:ℕ} (a b:M R s) (i:Z s) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pin:=fun {R:Type} [Field R] {s:ℕ} (H:Subgroup (M R s)ˣ) (m:Fin s→ X) a (t:M R s)=>t≠0 ∧
      (∀ i j,t i j≠0→ m i - m j=a) ∧
      ∀ f:MvPolynomial (Z s) R,(∀ x∈H,MvPolynomial.eval (coord x.val x.inv) f=0) →
        (MvPolynomial.eval₂ (Polynomial.C:R →+* Polynomial R)
          (fun i=>Polynomial.C (coord (1:M R s) 1 i) +
          (Polynomial.X:Polynomial R) * Polynomial.C (coord t (-t) i)) f).coeff 1=0
    let model:=fun {R:Type} [Field R] {s:ℕ} (G:Subgroup (M R s)ˣ)
        (w:Fin s→ X) (D:Finset (X × X)) =>
      let root:=fun a:X=>a≠0∧∃ A,pin G w a A
      (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^s=0)→ N=⊥) ∧
      (∀ a:X,∃ e:Fin s→ ℤ,∀ j,a j=∑ i,e i * w i j) ∧
      (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t) ∧
      (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→ ∃ t,g.val=T w t) ∧
      (∀ a b:X,(a,b)∈D↔(root a∧pair a b=2 ∧
        ∃ g∈G,∀ t:(J→ Rˣ),g.val * T w t * g.inv =
          T w (fun i=>t i / ev t a ^ b i)))
    ∃ (w:Fin n→ X) (S:Set (Bˣ → (M B n)ˣ)),
    let pt:=fun x:(M B n)ˣ=>coord x.val x.inv
    let L:=Submonoid.closure {x:(M B n)ˣ | ∃ a∈S,x∈Set.range a ∨ x⁻¹∈Set.range a}
    ∃ G:Subgroup (M B n)ˣ,
    0 < n ∧ (∀ a∈S,a 1=1 ∧ ∀ i:Z n,∃ (d:ℕ) (f:Polynomial ℤ),∀ t:Bˣ,
      t.val ^ d * pt (a t) i=f.eval₂ (Int.castRingHom B) t.val) ∧
    (∀ x,x∈G ↔ (∀ f:MvPolynomial (Z n) B,(∀ y∈L,MvPolynomial.eval (pt y) f=0) →
      MvPolynomial.eval (pt x) f=0)) ∧ model G w D) := by
  classical
  intro r K _ _ _
  dsimp only
  intro D hp hi hr hd
  let d : MinWeights.Data D := ⟨hp,hi,by
    intro a ha b hb
    unfold reflWeight
    rw [pairing_comm b.2 a.1]
    exact hr a ha b hb,fun a ha b hb => (hd a ha b hb).1⟩
  obtain ⟨n,p,hn,hs,hv⟩ := finitePacket d d.base
  refine ⟨n,p.w,lines K p,group K p,hn,fun a ha => ha.1,?_,(realization (K:=K) p hv hs).2.2⟩
  intro x
  constructor
  · intro hx f hf
    exact hx f (fun y hy => hf y ((generates p y).mp hy))
  · intro hx f hf
    exact hx f (fun y hy => hf y ((generates p y).mpr hy))
